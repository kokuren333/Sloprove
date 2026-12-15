let m;
onmessage=async ({data:d})=>{
  try {
    if(d.rom){
      const info=inspect(d.rom);
      const ir=lift(d.rom,plan);
      const {bytes,f}=compile(ir);
      m=await RomCore({print:()=>{},printErr:()=>{}});
      for(const r of ir) m._install(r.key,m.addFunction(f['f'+r.key],'ii'),+(r.plan!=='d'));
      const ptr=m._reserve_rom(d.rom.length);
      if(!ptr) throw Error('メモリ不足');
      m.HEAPU8.set(d.rom,ptr);
      if(!m._start_rom(ptr,d.rom.length)) throw Error('ROM を初期化できません');
      postMessage({info,ir,bytes});
    }else{
      m._specialize(+d.active);
      const p=m._frame(d.keys);
      if(!p) throw Error('実行停止 / 未対応命令または時間超過');
      const pixels=m.HEAPU8.slice(p,p+92160);
      const audio=d.sound?m.HEAPU8.slice(m._samples(),m._samples()+m._audio_size()):null;
      postMessage({pixels,audio,hits:m._stats(0)>>>0,reduced:m._stats(1)>>>0},[pixels.buffer]);
    }
  }catch(e){postMessage({error:String(e)})}
};
