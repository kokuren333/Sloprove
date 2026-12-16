'use strict';
const W=64, B=16, FULL=128*B, CANARY=0xA5;
const BASE=Object.freeze([0,100,2]);
const ensure=(v,msg)=>{if(!v)throw Error(msg);};
const ownConfig=c=>Array.isArray(c)&&c.length===3&&c.every(Number.isInteger)&&
  c[0]<=c[1]&&c[2]>0&&c[2]<=32767&&c[0]-c[2]>=-32768&&c[1]+c[2]<=32767;
function descriptor(buffer, offset, size, limits) {
  if(!Number.isSafeInteger(offset)||offset<0||offset>buffer.size||
      offset%limits.minStorageBufferOffsetAlignment!==0) throw Error('binding_offset');
  const effective=size===undefined?buffer.size-offset:size;
  if(!Number.isSafeInteger(effective)||effective<B||effective%4||effective>buffer.size-offset||
      effective>limits.maxStorageBufferBindingSize) throw Error('binding_size');
  // Set size explicitly even when omitted by caller: it is the same validated
  // bind range. Raw-omission test lane below checks WebGPU's default independently.
  return Object.freeze({buffer,offset,size:effective,capacity:Math.floor(effective/B)});
}
const outcome=(part,more={})=>Object.freeze({outcome:part,publishedRows:0,groups:0,...more});
function immutablePlan(n, src, dst, cfg, device, owned) {
  if(!Number.isSafeInteger(n)||n<0||n>0xffffffff) throw Error('n');
  if(!Array.isArray(cfg)||cfg.length!==3) throw Error('config');
  const config=Object.freeze([cfg[0],cfg[1],cfg[2]]);
  if(!ownConfig(config)) throw Error('config');
  const {buffer:inBuffer,offset:inOffset=0,size:inSize}=src;
  const {buffer:outBuffer,offset:outOffset=0,size:outSize}=dst;
  if(!owned.has(inBuffer)||!owned.has(outBuffer)) throw Error('not_owned');
  if(inBuffer===outBuffer) throw Error('same_buffer');
  const lim=device.limits;
  const input=descriptor(inBuffer,inOffset,inSize,lim);
  const output=descriptor(outBuffer,outOffset,outSize,lim);
  if(n>input.capacity||n>output.capacity) {
    const side=n>input.capacity?(n>output.capacity?'both':'input'):'output';
    return outcome('reject_batch',{reason:'undersized_'+side,capacity:[input.capacity,output.capacity]});
  }
  const groups=Math.ceil(n/W);
  if(groups>lim.maxComputeWorkgroupsPerDimension ||
    W>Math.min(lim.maxComputeWorkgroupSizeX,lim.maxComputeInvocationsPerWorkgroup)) throw Error('groups');
  return Object.freeze({n,groups,input,output,config,payloadBytes:n*B});
}
const gpuBinding=v=>({buffer:v.buffer,offset:v.offset,size:v.size});
function payload(n,c) {
  const bytes=new Uint8Array(B), d=new DataView(bytes.buffer);
  d.setUint32(0,n,true);
  c.forEach((v,i)=>d.setInt32(4*(i+1),v,true));
  return bytes;
}

class BatchEngine {
  #device; #own=new WeakSet(); #lost=null; #idle=true;
  #params; #pipeline; #unhandled=[];
  constructor(device){
    this.#device=device;
    this.lost=device.lost.then(info=>{this.#lost=info.reason;return info;});
    device.addEventListener('uncapturederror',ev=>this.#unhandled.push(ev.error.name));
  }
  get lostReason(){return this.#lost;}
  #active(){if(this.#lost!==null)throw Error('device_lost');}
  // Throw on both synchronous failures and asynchronously reported validation.
  // Public operations are serialized, so a scope cannot assign a concurrent
  // command's error to this call.
  async #scoped(make) {
    this.#active();
    const dev=this.#device, filters=['internal','out-of-memory','validation'];
    for(const f of filters)dev.pushErrorScope(f);
    let work;
    try{work=Promise.resolve(make());}catch(error){work=Promise.reject(error);}
    // Install handlers synchronously on all promises, including on loss.
    const parts=await Promise.allSettled([work,...filters.map(()=>dev.popErrorScope())]);
    this.#active();
    for (const p of parts.slice(1)) {
      if(p.status==='rejected')throw p.reason;
      if(p.value)throw p.value;
    }
    if(parts[0].status==='rejected')throw parts[0].reason;
    ensure(this.#unhandled.length===0,'uncaptured GPU error');
    return parts[0].value;
  }
  async #exclusive(fn) {
    ensure(this.#idle,'busy');this.#idle=false;
    try{return await fn();}finally{this.#idle=true;}
  }
  async initialize(shader) {return this.#exclusive(async()=>{
    const module=await this.#scoped(()=>this.#device.createShaderModule({code:shader}));
    const info=await module.getCompilationInfo();
    ensure(info.messages.every(m=>m.type!=='error'),info.messages.map(m=>m.message).join('; '));
    this.#pipeline=await this.#scoped(()=>this.#device.createComputePipelineAsync({layout:'auto',
        compute:{module,entryPoint:'tick'}}));
    this.#params=await this.#scoped(()=>this.#device.createBuffer({
      size:B,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST}));
  });}
  async storage(size) {return this.#exclusive(async()=>{
    ensure(Number.isSafeInteger(size)&&size>=B&&size%4===0&&size<=this.#device.limits.maxBufferSize,'allocation');
    const b=await this.#scoped(()=>this.#device.createBuffer({
      size,usage:GPUBufferUsage.STORAGE|GPUBufferUsage.COPY_DST|GPUBufferUsage.COPY_SRC}));
    this.#own.add(b);return b;
  });}
  async upload(buffer,offset,bytes) {return this.#exclusive(async()=>{
    ensure(this.#own.has(buffer)&&bytes instanceof Uint8Array&&Number.isSafeInteger(offset)&&offset>=0&&
        offset%4===0&&bytes.byteLength%4===0&&offset+bytes.byteLength<=buffer.size,'upload');
    await this.#scoped(()=>{
      this.#device.queue.writeBuffer(buffer,offset,bytes);
      return this.#device.queue.onSubmittedWorkDone();
    });
  });}
  #copySetup(encoder,buffer,offset,size) {
    const b=this.#device.createBuffer({size,usage:GPUBufferUsage.COPY_DST|GPUBufferUsage.MAP_READ});
    encoder.copyBufferToBuffer(buffer,offset,b,0,size);
    return b;
  }
  async #readStage(staging) {
    await staging.mapAsync(GPUMapMode.READ);
    this.#active();
    const bytes=new Uint8Array(staging.getMappedRange()).slice();staging.unmap();
    return bytes;
  }
  #dispatch(encoder,inResource,outResource,groups) {
    const bg=this.#device.createBindGroup({layout:this.#pipeline.getBindGroupLayout(0),entries:[
      {binding:0,resource:inResource},{binding:1,resource:outResource},
      {binding:2,resource:{buffer:this.#params,offset:0,size:B}}]});
    const pass=encoder.beginComputePass();
    pass.setPipeline(this.#pipeline);pass.setBindGroup(0,bg);
    pass.dispatchWorkgroups(groups,1,1);
    pass.end();
  }
  // Only validated batch inputs can use this public entrypoint; no plan injection.
  async run(n,src,dst,cfg=BASE) {return this.#exclusive(async()=>{
    if(this.#lost!==null)return outcome('device_lost',{reason:this.#lost});
    let plan;
    try{plan=immutablePlan(n,src,dst,cfg,this.#device,this.#own);}
    catch(error){return outcome('reject_batch',{reason:error.message});}
    if(plan.outcome)return plan;
    const capacity=[plan.input.capacity,plan.output.capacity];
    if(plan.groups===0)return outcome('empty',{capacity});
    let staged, groupsSubmitted=0;
    try {
      const bytes=await this.#scoped(()=>{
        this.#device.queue.writeBuffer(this.#params,0,payload(plan.n,plan.config));
        const encoder=this.#device.createCommandEncoder();
        this.#dispatch(encoder,gpuBinding(plan.input),gpuBinding(plan.output),plan.groups);
        staged=this.#copySetup(encoder,plan.output.buffer,plan.output.offset,plan.payloadBytes);
        this.#device.queue.submit([encoder.finish()]);
        groupsSubmitted=plan.groups; // API submission, not proof that the GPU ran.
        return Promise.allSettled([this.#device.queue.onSubmittedWorkDone(),this.#readStage(staged)])
            .then(([done,data])=>{
              if(done.status==='rejected')throw done.reason;
              if(data.status==='rejected')throw data.reason;
              return data.value;
            });
      });
      this.#active();
      return Object.freeze({outcome:'complete',capacity,groups:plan.groups,publishedRows:plan.n,bytes});
    } catch(error) {
      if(this.#lost!==null)return outcome('device_lost',{reason:this.#lost,groups:groupsSubmitted});
      return outcome('gpu_error',{reason:error.name||'error',groups:groupsSubmitted});
    } finally {if(staged)staged.destroy();}
  });}
  // Full physical byte capture is a fixture oracle, never a service result.
  async snapshot(buffer) {return this.#exclusive(async()=>{
    ensure(this.#own.has(buffer),'snapshot');
    let read;
    try{return await this.#scoped(()=>{
      const encoder=this.#device.createCommandEncoder();
      read=this.#copySetup(encoder,buffer,0,buffer.size);
      this.#device.queue.submit([encoder.finish()]);
      return this.#readStage(read);
    });}finally{if(read)read.destroy();}
  });}
  // Controlled test only. FIXED one workgroup, n=65, both views have >=64
  // valid rows and at least one view only 64. Even without length guard no
  // invocation in this test can address outside either effective binding.
  async guardProbe(src,dst,expect) {return this.#exclusive(async()=>{
    ensure(this.#own.has(src.buffer)&&this.#own.has(dst.buffer)&&src.buffer!==dst.buffer,'guard fixture');
    const l=this.#device.limits;
    const a=descriptor(src.buffer,src.offset,src.size,l), b=descriptor(dst.buffer,dst.offset,dst.size,l);
    ensure(a.capacity>=64&&b.capacity>=64&&Math.min(a.capacity,b.capacity)===64,'guard shape');
    ensure(typeof expect==='boolean','guard flag');
    await this.#scoped(()=>{
      this.#device.queue.writeBuffer(this.#params,0,payload(expect?65:64,BASE));
      const e=this.#device.createCommandEncoder();
      // Intentionally retain omitted size when supplied by the fixture.
      const raw=v=>v.size===undefined?{buffer:v.buffer,offset:v.offset}:{buffer:v.buffer,offset:v.offset,size:v.size};
      this.#dispatch(e,raw(src),raw(dst),1);
      this.#device.queue.submit([e.finish()]);
      return this.#device.queue.onSubmittedWorkDone();
    });
    return true;
  });}
  // Plain API mistake only: attempt an incompatible usage with no submission.
  async validationProbe(){return this.#exclusive(async()=>{
    const d=this.#device;
    let unused;
    try {
      await this.#scoped(()=>{unused=d.createBuffer({size:16,usage:GPUBufferUsage.MAP_READ|GPUBufferUsage.STORAGE});});
      return false;
    } catch(e) {return e instanceof GPUValidationError;}
    finally {if(unused)unused.destroy();}
  });}
}

const cfgOk=(c,row)=>{
  const [x,l,r,pad]=row,[lo,hi,k]=c;
  if(pad!==0||x<lo||x>hi||![[0,0],[0,1],[1,0],[1,1]].some(([a,b])=>l===a&&r===b))return [0,0,0,0];
  if(l===r)return [1,x,0,0];
  return [1,l===1?(x<lo+k?lo:x-k):(x>hi-k?hi:x+k),0,0];
};
const equal=(a,b,label)=>ensure(a.length===b.length&&a.every((x,i)=>x===b[i]),label);
const bytes=(rows)=>{const b=new Uint8Array(rows.length*B),v=new DataView(b.buffer);
   rows.forEach((row,i)=>row.forEach((x,j)=>v.setInt32(i*B+j*4,x,true)));return b;};
const hash=async bytes=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)))
  .map(v=>v.toString(16).padStart(2,'0')).join('');
const fill=(size)=>new Uint8Array(size).fill(CANARY);
const poison=size=>bytes(Array.from({length:size/B},()=>[42,0,1,0]));
const invalidLastRepl=(r,older,off)=>{const expected=older.slice();expected.set(r,off);return expected;};
const format=({outcome,capacity,groups,publishedRows,reason})=>({outcome,capacity,groups,publishedRows,reason});
const endpoint=(buffer,offset=0,size)=>({buffer,offset,size});
const knownTail='595bc1fa4c9c2dcc1097e846cc98a50952103330f65dc1244772cb889a4f22c1';
const knownShader='ef0657d5f0005e5bce37e08e5b35d6304b597d7b6ca246bc7b7666e0d2bdde22';

globalThis.fixture=async function(){
 const unavailable=reason=>({outcome:'unavailable',reason,secure:isSecureContext});
 if(!navigator.gpu)return unavailable('navigator.gpu absent');
 if(!globalThis.crypto?.subtle)return unavailable('source SHA-256 unavailable');
 const shader=document.getElementById('tick').textContent;
 const codeHash=await hash(new TextEncoder().encode(shader));
 ensure(codeHash===knownShader,'unchanged archived WGSL');
 let adapter, dev;
 try{adapter=await navigator.gpu.requestAdapter();}
 catch(error){return unavailable('requestAdapter: '+error.name);}
 if(!adapter)return unavailable('requestAdapter returned null');
 try{dev=await adapter.requestDevice();}
 catch(error){return unavailable('requestDevice: '+error.name);}
 const test=new BatchEngine(dev);
 const info=adapter.info, limits=dev.limits;
 const adapterInfo={vendor:info.vendor,architecture:info.architecture,device:info.device,
    description:info.description,isFallbackAdapter:info.isFallbackAdapter};
 let phase='compile';
 try {
   await test.initialize(shader);
   const a=Math.ceil(256/limits.minStorageBufferOffsetAlignment)*limits.minStorageBufferOffsetAlignment;
   const phys=a===256?FULL:2*a+2048;
   const results={};
   const rows=[[0,1,0,0],[99,0,1,0],[101,0,0,0],[1,1,0,0],[100,1,1,0],[10,2,0,0],[50,0,-1,0],
           [2147483647,0,1,0],[-2147483648,1,0,0],[10,-2147483648,2147483647,0],[20,0,0,7]];
   for(let i=rows.length;i<64;i++)rows.push([i,i%2,(i+1)%2,0]);
   rows.push([97,0,1,0]);
   ensure(rows.length===65,'row count');
   const wanted65=bytes(rows.map(v=>cfgOk(BASE,v)));
   const rowRejects=rows.map(v=>cfgOk(BASE,v)[0]).filter(v=>v===0).length;
   ensure(rowRejects===7,'invalid row fixture');
   phase='base 65';
   const src=await test.storage(FULL),dst=await test.storage(FULL);
   const srcInit=poison(FULL);srcInit.set(bytes(rows));
   await test.upload(src,0,srcInit);
   await test.upload(dst,0,fill(FULL));
   const baseSrc=endpoint(src),baseDst=endpoint(dst);
   let reads=0;
   const probe=[0,100,2];
   Object.defineProperty(probe,2,{get:()=>++reads===1?2:0});
   const empty=await test.run(0,baseSrc,baseDst,probe);
   ensure(empty.outcome==='empty'&&reads===1,'config values must be read once');
   let r=await test.run(65,baseSrc,baseDst);
   ensure(r.outcome==='complete'&&r.groups===2&&r.publishedRows===65&&
      r.capacity.join()==='128,128','base outcome '+JSON.stringify(format(r)));
   equal(r.bytes,wanted65,'base logical results');
   const after65=await test.snapshot(dst);
   equal(after65,invalidLastRepl(wanted65,fill(FULL),0),'base full physical readback');
   equal(await test.snapshot(src),srcInit,'base source read-only');
   results.full65={...format(r),rowRejects,fullOutputSHA:await hash(after65)};
   phase='reuse 3';
   const short=[[50,0,1,0],[98,1,0,0],[5,1,1,0]];
   const shortSrc=bytes(short), shortOut=bytes(short.map(v=>cfgOk(BASE,v)));
   await test.upload(src,0,shortSrc); // Same two GPUBuffer objects, no output reset.
   r=await test.run(3,baseSrc,baseDst);
   ensure(r.outcome==='complete'&&r.groups===1&&r.publishedRows===3,'short outcome');
   equal(r.bytes,shortOut,'short logical results');
   const after3=await test.snapshot(dst);
   equal(after3,invalidLastRepl(shortOut,after65,0),'short full physical readback');
   const tail=after3.slice(3*B),tailSHA=await hash(tail);
   ensure(tail.byteLength===2000&&tailSHA===knownTail,'CPU model tail fingerprint');
   equal(tail,after65.slice(3*B),'stale but untouched physical tail');
   const srcNow=invalidLastRepl(shortSrc,srcInit,0);
   equal(await test.snapshot(src),srcNow,'short source read-only');
   results.reuse3={...format(r),tailBytes:tail.byteLength,tailSHA};
   phase='empty and asymmetric capacity rejection';
   r=await test.run(0,baseSrc,baseDst);
   ensure(r.outcome==='empty'&&r.groups===0&&r.publishedRows===0,'empty');
   results.empty=format(r);
   for(const [key,input,output,reason] of [
         ['rejectInput',endpoint(src,0,1024),baseDst,'undersized_input'],
         ['rejectOutput',baseSrc,endpoint(dst,0,1024),'undersized_output'],
         ['rejectBoth',endpoint(src,0,1024),endpoint(dst,0,1024),'undersized_both'],
         ['rejectRowFraction',endpoint(src,0,1036),baseDst,'undersized_input'],
   ]){
     r=await test.run(65,input,output);
     ensure(r.outcome==='reject_batch'&&r.reason===reason&&r.groups===0&&r.publishedRows===0&&
        !('bytes'in r),key);
     equal(await test.snapshot(dst),after3,key+' changed bytes');
     results[key]=format(r);
   }
   const badSnap=await test.snapshot(dst);
   r=await test.run(3,endpoint(src,0,0),baseDst);
   ensure(r.outcome==='reject_batch'&&r.reason==='binding_size'&&!('bytes'in r),'explicit zero');
   results.zeroSize=format(r);
   r=await test.run(3,endpoint(src,4,1024),baseDst);
   ensure(r.outcome==='reject_batch'&&r.reason==='binding_offset','alignment');
   results.alignment=format(r);
   r=await test.run(3,baseSrc,endpoint(src,0,1024));
   ensure(r.outcome==='reject_batch'&&r.reason==='same_buffer','alias rejected');
   results.alias=format(r);
   equal(await test.snapshot(dst),badSnap,'invalid descriptors changed bytes');
   phase='offset views';
   const offsetSrc=await test.storage(phys),offsetDst=await test.storage(phys);
   const offsetA=a,offsetB=2*a;
   const shifted=poison(phys);shifted.set(bytes(rows),offsetA);
   await test.upload(offsetSrc,0,shifted);await test.upload(offsetDst,0,fill(phys));
   r=await test.run(65,endpoint(offsetSrc,offsetA,1024),endpoint(offsetDst,offsetB,1040));
   ensure(r.outcome==='reject_batch'&&r.capacity.join()==='64,65','offset reject');
   equal(await test.snapshot(offsetDst),fill(phys),'offset refusal changed bytes');
   results.offsetReject={...format(r),offsets:[offsetA,offsetB],sizes:[1024,1040]};
   r=await test.run(65,endpoint(offsetSrc,offsetA,1040),endpoint(offsetDst,offsetB,1040));
   ensure(r.outcome==='complete'&&r.capacity.join()==='65,65'&&r.groups===2,'offset exact 65');
   equal(r.bytes,wanted65,'offset exact logical');
   equal(await test.snapshot(offsetDst),invalidLastRepl(wanted65,fill(phys),offsetB),'offset exact physical');
   results.offsetExact65={...format(r),offsets:[offsetA,offsetB],sizes:[1040,1040]};
   await test.upload(offsetDst,0,fill(phys));
   r=await test.run(65,endpoint(offsetSrc,offsetA),endpoint(offsetDst,offsetB));
   ensure(r.outcome==='complete'&&r.capacity.join()===[Math.floor((phys-offsetA)/B),Math.floor((phys-offsetB)/B)].join(),
      'offset omitted capacity');
   equal(r.bytes,wanted65,'offset omitted logical');
   equal(await test.snapshot(offsetDst),invalidLastRepl(wanted65,fill(phys),offsetB),'offset omitted physical');
   equal(await test.snapshot(offsetSrc),shifted,'offset inputs read-only');
   results.offsetOmitted={...format(r),offsets:[offsetA,offsetB],physical:phys};
   phase='two exhaustive public configurations';
   results.allPublic=[];
   for(const config of [BASE,[0,152,1]]) {
     const rs=[];
     for(let x=config[0];x<=config[1];x++)
       for(let l=0;l<2;l++)for(let r=0;r<2;r++)rs.push([x,l,r,0]);
     const n=rs.length, capacity=Math.ceil(n/W)*W;
     const srcMany=await test.storage(capacity*B),dstMany=await test.storage(capacity*B);
     const inBytes=poison(capacity*B);inBytes.set(bytes(rs));
     await test.upload(srcMany,0,inBytes);await test.upload(dstMany,0,fill(capacity*B));
     const out=await test.run(n,endpoint(srcMany),endpoint(dstMany),config);
     const spec=bytes(rs.map(v=>cfgOk(config,v)));
     ensure(out.outcome==='complete'&&out.publishedRows===n&&out.groups===capacity/W,'all public admission');
     equal(out.bytes,spec,'all public result mismatches');
     equal(await test.snapshot(srcMany),inBytes,'all public input changed');
     equal(await test.snapshot(dstMany),invalidLastRepl(spec,fill(capacity*B),0),'all public suffix changed');
     results.allPublic.push({config,n,groups:out.groups,unpublishedRows:capacity-n,digest:await hash(out.bytes)});
   }
   phase='one workgroup guard with valid in-view IDs only';
   const shortenedOffset=4*a, guardPhys=shortenedOffset+1024;
   const guardSrc=await test.storage(guardPhys),guardDst=await test.storage(guardPhys);
   const guardData=poison(guardPhys);guardData.set(bytes(rows.slice(0,64)),shortenedOffset);
   await test.upload(guardSrc,0,guardData);
   const inputShort=endpoint(guardSrc,shortenedOffset), outputShort=endpoint(guardDst,shortenedOffset);
   const inputLong=endpoint(guardSrc,0,2048), outputLong=endpoint(guardDst,0,2048);
   const guardCases=[
     ['guardShortInputOmitted',inputShort,outputLong],
     ['guardShortOutputOmitted',inputLong,outputShort],
     ['guardShortInputExplicit',endpoint(guardSrc,a,1024),outputLong],
     ['guardShortOutputExplicit',inputLong,endpoint(guardDst,2*a,1024)]
   ];
   for(const [key,input,output] of guardCases) {
     await test.upload(guardDst,0,fill(guardPhys));
     await test.guardProbe(input,output,true);
     equal(await test.snapshot(guardDst),fill(guardPhys),key+': n=65 modified bytes');
     await test.guardProbe(input,output,false);
     const v=new DataView(guardData.buffer), expectedRows=[];
     for(let i=0;i<64;i++)
        expectedRows.push(cfgOk(BASE,[0,1,2,3].map(k=>v.getInt32(input.offset+i*B+4*k,true))));
     const want=bytes(expectedRows);
     equal(await test.snapshot(guardDst),invalidLastRepl(want,fill(guardPhys),output.offset),
           key+': n=64 positive control');
     results[key]={dispatchedGroups:1,maxId:63,n65NoWrites:true,n64Writes:64,
          inputExplicitSize:input.size??null,outputExplicitSize:output.size??null};
   }
   phase='validation and loss';
   const captured=await test.validationProbe();
   ensure(captured,'GPUValidationError not captured');
   r=await test.run(3,baseSrc,baseDst);
   ensure(r.outcome==='complete'&&r.publishedRows===3,'validation did not recover');
   equal(r.bytes,shortOut,'recovered output');
   results.validation={captured,recovered:true};
   const beforeLossUploads=await test.snapshot(src);
   equal(beforeLossUploads,srcNow,'previous setup');
   const pending=test.run(65,baseSrc,baseDst);
   dev.destroy();
   const [during,loss]=await Promise.all([pending,test.lost]);
   ensure(loss.reason==='destroyed'&&['device_lost','gpu_error'].includes(during.outcome)&&
       during.groups===2&&during.publishedRows===0&&!('bytes'in during),'loss pending submitted or published');
   const lost=await test.run(3,baseSrc,baseDst);
   ensure(lost.outcome==='device_lost'&&lost.publishedRows===0&&!('bytes'in lost),'loss after notice');
   results.deviceLoss={reason:loss.reason,during:format(during),after:format(lost)};
   return {outcome:'pass',shaderSHA:codeHash,adapter:adapterInfo,secure:isSecureContext,limits:{
      minStorageBufferOffsetAlignment:limits.minStorageBufferOffsetAlignment,
      maxStorageBufferBindingSize:limits.maxStorageBufferBindingSize,
      maxComputeWorkgroupsPerDimension:limits.maxComputeWorkgroupsPerDimension,
      maxComputeWorkgroupSizeX:limits.maxComputeWorkgroupSizeX,
      maxComputeInvocationsPerWorkgroup:limits.maxComputeInvocationsPerWorkgroup},results};
 }catch(error){return {outcome:'failed',phase,adapter:adapterInfo,reason:error.message};}
 finally{if(test.lostReason===null)dev.destroy();}
};

document.getElementById('rerun').addEventListener('click',async()=>{
 const button=document.getElementById('rerun'), log=document.getElementById('log');
 button.disabled=true;log.textContent='実行中…';
 try{log.textContent=JSON.stringify(await fixture(),null,2);}
 catch(error){log.textContent=String(error);}
 finally{button.disabled=false;}
});
