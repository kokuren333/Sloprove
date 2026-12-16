from pathlib import Path
import re,difflib
for name, points in {
 'SessionEntry': [('Kernel_sessionRunRaw','INPUT'),('Kernel_sessionBootRawAt','CAP')],
 'Entry':[('Lang_checkClosedWeighted','WEIGHT')],
 'BootSession':[('Kernel_bootSession','RESTORE')],
 'Restore':[('Kernel_runRestored','START')],
 'VM':[('VM_step','STEP')],
}.items():
 p=Path(name+'.c')
 old=t=p.read_text()
 for key,event in points:
    match=re.search(r'^LEAN_EXPORT .*?'+key+r'\([^;\n]*\)\{\n',t,re.M)
    assert match,key
    pos=match.end()
    t=t[:pos]+'event("'+event+'");\n'+t[pos:]
 def hook(target,line):
    assert t.count(target)==1,target
    return t.replace(target,line+target)
 if name=='Entry':
    t=hook('lean_dec_ref(v_r_204_);','event("OVER");\n')
    t=hook('v___x_208_ = l_AxiomLang_checkClosed','event("TYPE");\n')
 if name=='SessionEntry':
    t=hook('v___x_59_ = l_AxiomVM_compile','event("COMPILE");\n')
    t=hook('v___x_57_ = lean_box(0);','event("CHECK_NONE");\n')
 if name=='BootSession':
    t=hook('v___x_8_ = lean_box(0);','event("MISMATCH");\n')
    t=hook('v___x_9_ = lean_alloc_ctor','event("ALLOW");\n')
 t='extern void event(const char*);\n'+t
 print(''.join(difflib.unified_diff(old.splitlines(True),t.splitlines(True),'a/'+p.name,'b/'+p.name)),end='')
 p.write_text(t)
