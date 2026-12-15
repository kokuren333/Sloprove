from pathlib import Path
from demo import cartridge
import sys, json, html, base64
core,work,out=map(Path,sys.argv[1:])
table=(work/'table').read_text().strip()
assert len(table)==768 and set(table)==set('dizf')
source='const plan='+json.dumps(table)+';\n'+'\n'.join(p.read_text() for p in
         [work/'core.js',Path('compiler.js'),Path('worker.js')])
demo=cartridge()
(out/'star-hop.gb').write_bytes(demo)
page=Path('page.html').read_text().replace('@LICENSE@',html.escape((core/'LICENSE').read_text()))
page=page.replace('@DEMO@',base64.b64encode(demo).decode()).replace('@WORKER@',json.dumps(source).replace('<',r'\u003c'))
(out/'index.html').write_text(page)
