"""Original cartridge. Coordinates use OAM's +8/+16 offsets."""
def cartridge():
    rom=bytearray(32768)
    rom[256:259]=bytes([195,80,1])
    rom[308:316]=b'STAR HOP'
    rom[333]=(-sum(rom[308:333])-25)&255
    pc=336
    def emit(*b):
        nonlocal pc
        rom[pc:pc+len(b)]=bytes(b)
        pc+=len(b)
    def jump(op,addr):
        emit(op,addr&255,addr>>8)
    def wait(op):
        addr=pc
        emit(0xf0,68,254,144)
        jump(op,addr)
    emit(243,49,254,255,240,64,230,128,40,7)
    wait(218)
    emit(175,224,64)
    for port in (104,106):
        emit(62,128,224,port)
        for color in (0x7fff,0x47ff,0x2f77,0x1481):
            for octet in (color&255,color>>8):
                emit(62,octet,224,port+1)
    tiles=[
        ['00000000']*8,
        ['00333300','03222230','32222223','32113113','32113113','32222223','03222230','03000030'],
        ['00030000','00313000','00313000','33111333','03111130','00311300','03133130','03000030'],
        ['33333333','32222223','32333333']+['32333323']*4+['33333333'],
        ['33333333','33333333','33313333','33111333','33313333']+['33333333']*3,
        ['33333333']*8]
    jump(33,0x8000)
    for tile in tiles:
        for row in tile:
            for shift in [0,1]:
                emit(54,sum(((int(p)>>shift)&1)<<(7-x) for x,p in enumerate(row)),35)
    jump(33,0x9800)
    for y in range(18):
        for x in range(32):
            t=3 if x in (0,19) or y in (0,17) else 4 if (x*7+y*13)%23==0 else 5
            emit(54,t,35)
    jump(33,0xfe00)
    emit(175,6,160,34,5,32,252)
    emit(62,228,224,71,224,72,62,147,224,64)
    emit(22,40,30,80,38,120,46,80,14,0)
    loop=pc
    wait(210)
    wait(218)
    emit(62,32,224,0,240,0,240,0,47,230,15,238,0,71)
    for i,(reg,limit,change) in enumerate([(122,144,20),(122,16,21),(123,24,29),(123,144,28)]):
        emit(203,64+i*8,40,6,reg,254,limit,40,1,change)
    for reg,sub in [(122,148),(123,149)]:
        emit(reg,sub,198,7,254,15,48,0)
        if reg==122: first=pc-1
    second=pc-1
    emit(229,33,6,152,6,0,9,54,2,225,12,121,254,8,32,6,175,234,4,254,24,254)
    emit(124,198,47,230,127,198,16,103,125,198,29,230,95,198,32,111)
    for pos in (first,second): rom[pos]=pc-pos-1
    for i,reg in enumerate([123,122,1,None,125,124,2]):
        if reg is None: continue
        if reg<3: emit(62,reg)
        else: emit(reg)
        jump(234,0xfe00+i)
    jump(195,loop)
    return rom
