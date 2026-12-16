#!/usr/bin/env bash
# Reproduce the QOI RGB specialization comparison. No source or binary is executed from the network.
# The optional second argument is a local copy of the exact upstream MIT-licensed qoi.h.
# Usage: bash reproduce-qoi-rgb-wasm.sh OUTPUT_DIR [PINNED_QOI_HEADER]
# Original measurement toolchain: Clang and LLD 19.1.7, Node 24.24.0 (V8 13.6), Linux x86-64.
# Requires Bash, Python 3, a wasm32-enabled Clang and wasm-ld, and Node.js.
# Use the same Clang/LLD build to ask for identical bytes, and record the actual compiler and runtime versions.
# QOI_PREPARE_ONLY=1 stages and inspects the sources without compiling or running the benchmark.
# The QOI copyright and MIT license are retained in the downloaded header.
# Results and scope: https://geistrank.slophilia.com/t/34#p20
set -euo pipefail
[ "$#" -ge 1 ] && [ "$#" -le 2 ] || { printf '%s\n' 'usage: reproduce-qoi-rgb-wasm.sh OUTPUT_DIR [PINNED_QOI_HEADER]' >&2; exit 2; }
out=$1
mkdir -- "$out"
if [[ "$#" -eq 2 ]]; then
  cp -- "$2" "$out/qoi.h"
else
  curl --proto '=https' --proto-redir '=https' --fail --silent --show-error --location --max-time 60 'https://raw.githubusercontent.com/phoboslab/qoi/ffb2d2cb74a1de60819b21b939f7209aa53e91c1/qoi.h' --output "$out/qoi.h"
fi
(cd -- "$out"; printf '%s  %s\n' '7de6fca1a285b1c20d38f2723dec8b774eb9f144edb9710800a95feeea09375a' qoi.h | sha256sum -c -)

cat > "$out/build.sh" <<'QOI_REPRO_FILE_END_0_421'
#!/bin/bash
set -euo pipefail
mkdir -p compat
printf '#include <stddef.h>\n' > compat/stdlib.h
printf '#include <stddef.h>\nvoid *memset(void *,int,size_t);\n' > compat/string.h
names=(generic guarded specialized)
for i in 0 1 2; do
  "${CLANG:-clang}" --target=wasm32 -O3 -Icompat -DMODE="$i" -mbulk-memory -c wrapper.c -o "${names[i]}.o"
  "${WASM_LD:-wasm-ld}" --no-entry --strip-all --export=encode --export=input_ptr --export=output_ptr --export-memory \
  -z stack-size=65536 "${names[i]}.o" -o "${names[i]}.wasm"
done
QOI_REPRO_FILE_END_0_421

cat > "$out/wrapper.c" <<'QOI_REPRO_FILE_END_1_421'
#include <stddef.h>
#define N 1048576u
static unsigned char input[4*N], output[5*N+22];
static void *alloc(size_t n) { return n<=sizeof(output)?output:NULL; }
#define QOI_NO_STDIO
#define QOI_IMPLEMENTATION
#define QOI_MALLOC(n) alloc(n)
#define QOI_FREE(p) ((void)0)
#if MODE == 2
#include "qoi-rgb.h"
#else
#include "qoi.h"
#endif
void *input_ptr(void) { return input; }
void *output_ptr(void) { return output; }
int encode(unsigned w,unsigned h,unsigned c,unsigned colorspace,unsigned size) {
  if (!w || !h || h>N/w || colorspace>1) return -1;
#if MODE
  if (c!=3 || size!=w*h*3) return -1;
  qoi_desc d={w,h,3,colorspace};
#else
  if ((c!=3 && c!=4) || size!=w*h*c) return -1;
  qoi_desc d={w,h,c,colorspace};
#endif
  int n=0;
  return qoi_encode(input,&d,&n) ? n : -2;
}
QOI_REPRO_FILE_END_1_421

cat > "$out/specialize.py" <<'QOI_REPRO_FILE_END_2_421'
from pathlib import Path
s=Path('qoi.h').read_text()
start=s.index('void *qoi_encode(const void *data, const qoi_desc *desc, int *out_len) {')
end=s.index('void *qoi_decode(',start)
a=s[start:end]
assert a.count('desc->channels') == 7
Path('qoi-rgb.h').write_text(s[:start]+a.replace('desc->channels','3')+s[end:])
QOI_REPRO_FILE_END_2_421

cat > "$out/check.cjs" <<'QOI_REPRO_FILE_END_3_421'
const fs=require('node:fs'), A=require('node:assert/strict'), os=require('node:os');
const variants=['generic','guarded','specialized'].map(name=>{
  const m=new WebAssembly.Module(fs.readFileSync(name+'.wasm'));
  A.deepEqual(WebAssembly.Module.imports(m),[]);
  const e=new WebAssembly.Instance(m).exports, mem=Buffer.from(e.memory.buffer), input=e.input_ptr(),out=e.output_ptr();
  return {name,e,mem,input,out,load:x=>x.copy(mem,input),encode:(w,h,c,s,n)=>e.encode(w,h,c,s,n),
    result:n=>Buffer.from(mem.subarray(out,out+n))};
});
function decode(q,w,h,c,s) {
  A.equal(q.subarray(0,4).toString(),'qoif');A.equal(q.readUInt32BE(4),w);A.equal(q.readUInt32BE(8),h);
  A.equal(q[12],c);A.equal(q[13],s);
  let p=[0,0,0,255],idx=Array.from({length:64},()=>[0,0,0,0]), off=14, k=0;
  const raw=Buffer.alloc(w*h*c);
  const take=()=>{A.ok(off<q.length-8);return q[off++]};
  const push=()=>{A.ok(k<raw.length);for(let j=0;j<c;j++)raw[k++]=p[j]};
  while(k<raw.length) {
    let t=take(),run=1;
    if(t===254) p=[take(),take(),take(),p[3]];
    else if(t===255) p=[take(),take(),take(),take()];
    else switch(t>>6) {
      case 0:p=idx[t].slice();break;
      case 1:p=[p[0]+((t>>4)&3)-2,p[1]+((t>>2)&3)-2,p[2]+(t&3)-2,p[3]];break;
      case 2:{let g=(t&63)-32,u=take();p=[p[0]+g+(u>>4)-8,p[1]+g,p[2]+g+(u&15)-8,p[3]];break;}
      case 3:run=(t&63)+1;break;
    }
    p=p.map(x=>x&255);
    idx[(p[0]*3+p[1]*5+p[2]*7+p[3]*11)&63]=p.slice();
    for(let r=0;r<run;r++)push();
  }
  A.deepEqual(q.subarray(off),Buffer.from([0,0,0,0,0,0,0,1]));return raw;
}
let state=0xdec0ded, cases=0;
function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0}
function image(w,h,type){
  const b=Buffer.alloc(w*h*3);
  for(let i=0;i<w*h;i++) for(let j=0;j<3;j++) b[3*i+j]=type===0?0:type===1?(Math.floor(i/256)*31+j*7):type===2?(i+j*37):type===3?rand():((i%5===0?27:13)+j*17);
  return b;
}
function accept(w,h,s,b,c=3,list=variants){
  let expected;
  for(const v of list){v.load(b);const n=v.encode(w,h,c,s,b.length);A.ok(n>=22);const q=v.result(n);
    if(expected)A.deepEqual(q,expected); else expected=q; A.deepEqual(decode(q,w,h,c,s),b);}
  ++cases;
}
for(let i=0;i<256;i++){
  const w=1+(rand()%31),h=1+(rand()%25);
  accept(w,h,i%2,image(w,h,i%5));
}
for(const w of [1,2,61,62,63,64,123,124,125,1048576]) accept(w,1,0,image(w,1,0));
const workloads=['flat','runs','ramp','noise','palette'].map((name,t)=>({name,b:image(512,512,t)}));
for(const {b} of workloads)accept(512,512,1,b);
for(const v of variants) for(const args of [[0,1,3,0,0],[1,0,3,0,0],[65536,65536,3,0,0],[1048577,1,3,0,3145731],[1,1,0,0,0],[1,1,2,0,2],[1,1,256,0,256],[1,1,3,2,3],[1,1,3,0,2],[1,1,3,0,4],[1,1,3,0,0xffffffff]])A.equal(v.encode(...args),-1);
const rgba=Buffer.from([1,2,3,0,10,45,99,255]);
accept(2,1,0,rgba,4,variants.slice(0,1));
for(const v of variants.slice(1)){v.load(rgba);A.equal(v.encode(2,1,4,0,8),-1);A.equal(v.encode(2,1,4,0,6),-1);}
console.log({cases,rgb:cases-1,wrongArgumentRejects:37,node:process.version,v8:process.versions.v8,cpu:os.cpus()[0].model});
function median(x){return [...x].sort((a,b)=>a-b)[x.length>>1]}
const orders=[[0,1,2],[1,2,0],[2,0,1],[2,1,0],[0,2,1],[1,0,2]];
for(const {name,b} of workloads){
  for(const v of variants) {v.load(b);for(let i=0;i<25;i++)v.encode(512,512,3,1,b.length);}
  const timings=[[],[],[]];
  for(let r=0;r<18;r++) for(const j of orders[r%6]){
    const v=variants[j], t=process.hrtime.bigint();let sum=0;
    for(let i=0;i<15;i++)sum+=v.encode(512,512,3,1,b.length);
    const elapsed=Number(process.hrtime.bigint()-t)/1e6/15;
    A.ok(sum>0);timings[j].push(elapsed);
  }
  console.log(JSON.stringify({name,ms:timings.map(median),speedup:timings.slice(1).map(ts=>median(ts.map((x,i)=>timings[0][i]/x))),min:timings.map(x=>Math.min(...x)),max:timings.map(x=>Math.max(...x)),rounds:timings}));
}
QOI_REPRO_FILE_END_3_421

cat > "$out/SHA256SUMS" <<'QOI_REPRO_FILE_END_4_421'
a74a75a260095c2c17d01fb91e41552777dab7874fc89b6f5822103c8972588f  generic.wasm
40f0823629c416b953b0c2f24a1b4430b122502238ac44e41d8de45f420688f0  guarded.wasm
cb5cdb993f22298e1eab8ee67605c4b2df484ba2fc0adb67bf995e82955881d6  specialized.wasm
QOI_REPRO_FILE_END_4_421

(
  cd -- "$out"
  python3 specialize.py
  if [[ "${QOI_PREPARE_ONLY:-0}" == 1 ]]; then
    printf "%s\n" "Prepared and verified source; no Wasm built."
    exit 0
  fi
  "${CLANG:-clang}" --version
  "${WASM_LD:-wasm-ld}" --version
  bash build.sh
  wc -c generic.wasm guarded.wasm specialized.wasm
  sha256sum generic.wasm guarded.wasm specialized.wasm
  node check.cjs
)
