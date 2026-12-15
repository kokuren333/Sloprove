"""Exercise the exact shipped worker via Firefox, offline."""
import sys
from pathlib import Path
from playwright.sync_api import sync_playwright

with sync_playwright() as p:
    browser = p.firefox.launch()
    page = browser.new_page()
    page.goto(Path(sys.argv[1]).resolve().as_uri())
    for _ in range(100):
        if page.evaluate("Number(document.querySelector('#reduced').textContent)>10"): break
        page.wait_for_timeout(100)
    else: raise AssertionError("demo stalled")
    page.click('#pause')
    page.wait_for_timeout(100)
    result=page.evaluate("""async () => {
      const run=(w,msg)=>new Promise((resolve,reject)=>{
        w.onmessage=e=>resolve(e.data);w.onerror=reject;w.postMessage(msg);
      });
      const bad=demo.slice();bad[333]^=1;
      const check=new Worker(url);
      if(!(await run(check,{rom:bad})).error)throw Error('invalid header accepted');
      check.terminate();
      const all=demo.slice();
      let idx=5000;
      for(const b of [230,238,246])for(let k=0;k<256;k++){all[idx++]=b;all[idx++]=k}
      const c=new Worker(url);
      const compiled=await run(c,{rom:all});
      if(compiled.ir.length!==768)throw Error('coverage');
      c.terminate();
      const report=[];
      for(const flag of [0,128]){
        const cart=demo.slice();cart[323]=flag;cart[333]=(cart[333]-flag)&255;
        const a=new Worker(url), b=new Worker(url);
        const init=await Promise.all([a,b].map(w=>run(w,{rom:cart})));
        let first, moved=false, result;
        for(let i=0;i<240;i++){
          const keys=i<15?0:i<100?1:i<180?8:2;
          const [x,y]=await Promise.all([a,b].map(w=>run(w,{active:w===b,keys,sound:true})));
          if(x.error||y.error)throw Error([flag,i,x.error,y.error].join());
          for(const key of ['pixels','audio']){
            if(x[key].length!==y[key].length||!x[key].every((v,j)=>v===y[key][j]))
              throw Error('mismatch '+i+' '+key);
          }
          if(i===14)first=x.pixels;
          if(i===90)moved=first.some((v,j)=>v!==x.pixels[j]);
          if(x.hits)throw Error('baseline');
          result=y;
        }
        if(!moved||!result.reduced)throw Error('flag='+flag+' moved='+moved+' reduced='+result.reduced);
        report.push([init[0].info,result.hits,result.reduced]);
        a.terminate();b.terminate();
      }
      return report;
    }""")
    print(result)
    browser.close()
