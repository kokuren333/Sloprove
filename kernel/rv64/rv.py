import ctypes as c, re,sys
L=c.CDLL('libLLVM-21.so')
p,s,i=c.c_void_p,c.c_char_p,c.c_int
def f(name,ret,*args):
    fn=getattr(L,'LLVM'+name)
    fn.restype=ret
    fn.argtypes=[a for a,b in args]
    return fn(*[b for a,b in args])
for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
    f('InitializeRISCV'+part,None)
ctx=f('ContextCreate',p)
tr=b'riscv64-unknown-elf'
t=p()
err=s()
if f('GetTargetFromTriple',i,(s,tr),(p,c.byref(t)),(p,c.byref(err))):sys.exit(err.value)
tm=f('CreateTargetMachine',p,(p,t),(s,tr),(s,b'generic-rv64'),(s,b'+m,+a,+c'),(i,2),(i,1),(i,5))
for src in sys.argv[1:]:
    ir=re.sub(r' "target-features"="[^"]+"','',open(src).read())
    ir=re.sub(r"^module asm[(].*$","",ir,flags=re.M).replace('\n    "','\nmodule asm "')
    # Preserve individual GC units in the C API backend.
    ir=re.sub(r'^define (.*?@([\w.$]+)\(.*?\).*?)( \{)$',r'define \1 section ".text.\2"\3',ir,flags=re.M)
    ir=re.sub(r"^@([\w.$]+) = (?!external)(.*(?:global|constant) .*)$",lambda m:m[0]+(', section ".bss.' if m[1]=="pool" else ', section ".data.')+m[1]+'"',ir,flags=re.M)
    ir=ir.replace(" nocreateundeforpoison "," ")
    ir=ir.replace(", target_mem: none","")
    data=ir.encode()
    buf=f('CreateMemoryBufferWithMemoryRangeCopy',p,(s,data),(c.c_size_t,len(data)),(s,b'input'))
    mod=p()
    if f('ParseIRInContext',i,(p,ctx),(p,buf),(p,c.byref(mod)),(p,c.byref(err))):sys.exit(err.value)
    if f('TargetMachineEmitToFile',i,(p,tm),(p,mod),(s,(src+'.o').encode()),(i,1),(p,c.byref(err))):sys.exit(err.value)
