function inspect(r) {
  const size = r[0x148];
  if (size > 8 || r.length !== 32768 * 2**size) throw Error('ROM サイズがヘッダーと一致しません');
  if (![0,1,2,3,5,6,8,9,15,16,17,18,19,25,26,27,28,29,30].includes(r[327]) || r[329]>5)
    throw Error('未対応のカートリッジです');
  let check=0;
  for(let i=308;i<=332;i++) check=(check-r[i]-1)&255;
  if(check!==r[333]) throw Error('ヘッダーのチェックサムが一致しません');
  return (r[323]&128?'GBC':'GB')+' / '+r.length/1024+' KiB';
}

function lift(rom, table) {
  const keys=new Set();
  for(let i=0;i+1<rom.length;i++){
    const b=rom[i];
    if(b===230||b===238||b===246) keys.add((b-230)*32+rom[i+1]);
  }
  return Array.from(keys,key=>({key,op:key>>8,k:key&255,plan:table[key]}));
}

function compile(ir) {
  const u=n=>n<128?[n]:[128|(n&127),...u(n>>>7)];
  const section=(id,bytes)=>[id,...u(bytes.length),...bytes];
  const count=u(ir.length);
  const names=[], bodies=[];
  for(const [i,{key,op,k,plan}] of ir.entries()){
    const name=Array.from('f'+key,c=>c.charCodeAt(0));
    names.push(name.length,...name,0,...u(i));
    const literal=v=>[65,...(v<64?[v]:[128|(v&127),v>>7])];
    const code={i:[32,0],z:literal(0),f:literal(255),
                d:[32,0,...literal(k),[113,115,114][op]]}[plan];
    bodies.push(code.length+2,0,...code,11);
  }
  const bytes=new Uint8Array([0,97,115,109,1,0,0,0,
    ...section(1,[1,96,1,127,1,127]),...section(3,[...count,...ir.map(()=>0)]),
    ...section(7,[...count,...names]),...section(10,[...count,...bodies])]);
  const f=new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
  for(const {key,op,k} of ir){
    for(let x=0;x<256;x++){
      if(f['f'+key](x)!==[x&k,x^k,x|k][op]) throw Error('Wasm 照合失敗');
    }
  }
  return {bytes,f};
}
