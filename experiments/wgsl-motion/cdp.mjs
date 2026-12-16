// Test-owned document only. CDP over two inherited pipes; no HTTP server.
import {createHash} from 'node:crypto';
import {existsSync, mkdtempSync, readFileSync} from 'node:fs';
import {spawn} from 'node:child_process';
import {join,dirname} from 'node:path';
import {tmpdir} from 'node:os';
import {pathToFileURL} from 'node:url';

const chromePath=process.env.CHROME;
if (!chromePath || !existsSync(chromePath)) throw Error('Set CHROME to a verified Chrome for Testing headless shell.');
const chromeDir=dirname(chromePath);
const hash=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const executable=hash(chromePath);
const swiftLib=hash(join(chromeDir,'libvk_swiftshader.so'));
const swiftManifest=hash(join(chromeDir,'vk_swiftshader_icd.json'));
if (executable!==process.env.CHROME_SHA || swiftLib!==process.env.SWIFT_SHA ||
    swiftManifest!==process.env.ICD_SHA) throw Error('Verified browser, SwiftShader or manifest SHA mismatch.');
const profile=mkdtempSync(join(tmpdir(),'profile-'));
const opts=['--headless','--disable-dev-shm-usage','--remote-debugging-pipe',
 '--disable-background-networking','--disable-component-update','--no-first-run',
 '--disable-extensions','--ignore-gpu-blocklist','--enable-unsafe-webgpu','--enable-unsafe-swiftshader',
 '--use-gl=angle','--use-angle=swiftshader','--use-webgpu-adapter=swiftshader',
 '--user-data-dir='+profile,'about:blank'];
if (process.env.EPHEMERAL_NO_CHROME_SANDBOX==='1')opts.unshift('--no-sandbox');
const browser=spawn(chromePath,opts,{stdio:['ignore','ignore',process.env.VERBOSE?'inherit':'ignore','pipe','pipe'],cwd:chromeDir});
const track=new Map();
const ctl=browser.stdio[3], resp=browser.stdio[4];
let seq=0,buf=Buffer.alloc(0);
function fail(error) {
 for(const p of track.values()) p.reject(error);
 track.clear();
}
resp.on('data',s=>{
 buf=Buffer.concat([buf,s]);
 for(let i;(i=buf.indexOf(0))!==-1;) {
   const m=JSON.parse(buf.subarray(0,i).toString('utf8'));buf=buf.subarray(i+1);
   const p=track.get(m.id);
   if(p) { track.delete(m.id); m.error?p.reject(Error(JSON.stringify(m.error))):p.resolve(m.result); }
 }
});
browser.on('error',fail);
browser.on('exit',(code,signal)=>fail(Error('browser exited: '+code+' '+signal)));
const watchdog=setTimeout(()=>{fail(Error('CDP timed out'));browser.kill();},60000);
function req(method,params={},sessionId){
 return new Promise((resolve,reject)=>{const id=++seq;track.set(id,{resolve,reject});
  ctl.write(JSON.stringify({id,method,params,sessionId})+'\0',e=>{if(e)reject(e)});});
}
const mode='test';
// A file URL is a potentially trustworthy context in this Chrome run. No file
// access flags: the pre-expanded script is ordinary inline JS on this page.
const pageFile=pathToFileURL(process.env.PAGE);
try {
 const version=await req('Browser.getVersion');
 const {targetInfos}=await req('Target.getTargets');
 const page=targetInfos.find(x=>x.type==='page');
 const {sessionId}=await req('Target.attachToTarget',{targetId:page.targetId,flatten:true});
 const url=pageFile.href;
 {
  const nav=await req('Page.navigate',{url},sessionId);
  if(nav.errorText) throw Error(nav.errorText);
 }
 let adapter;
 for(let i=0;i<50;i++){
   const node=await req('Runtime.evaluate',{expression:"typeof globalThis.fixture",returnByValue:true},sessionId);
   if (node?.result?.value==='function') break;
   if(i===49) throw Error('test-owned page did not load');
   await new Promise(r=>setTimeout(r,50));
 }
 const probe="globalThis.fixture()";
 const result=await req('Runtime.evaluate',{expression:probe,returnByValue:true,awaitPromise:true},sessionId);
 if(result.exceptionDetails) throw Error(result.exceptionDetails.exception?.description||result.exceptionDetails.text);
 ({value:adapter}=result.result);
 if(mode!=='probe' && adapter?.outcome==='pass' && (adapter.adapter.architecture!=='swiftshader'||adapter.adapter.isFallbackAdapter!==true)) {
   throw Error('Expected software SwiftShader; no result promoted.');
 }
 let renderer;
 try{
   const gpuInfo=await req('SystemInfo.getInfo');
   const gpu=gpuInfo.gpu;
   renderer={devices:gpu.devices, glRenderer:gpu.auxAttributes?.glRenderer};
 }catch{}
 console.log(JSON.stringify({mode,browser:{product:version.product,revision:version.revision,protocol:version.protocolVersion,
      executable,swiftLib,swiftManifest,renderer},observation:adapter},null,2));
 if(!adapter || (mode!=='probe' && adapter.outcome!=='pass')) process.exitCode=1;
} finally {
 clearTimeout(watchdog);
 browser.kill();
}
