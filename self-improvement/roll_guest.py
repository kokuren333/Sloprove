"""Fixed test caller for eight-sample frames. Only fixture data carries predictions."""
from guest import console

# Header bytes: length, window count, reset index, fault index, flips,
# three padding bytes, eight offsets. Then 64 little-endian signed words.
ROW_BYTES = 528
MODES = ("full", "adjacent", "both", "adaptive", "synth")


def scan(block):
    # s11 is the current frame. Only the frozen a0/a1 blocks may be called.
    code = ["li s8,0"]
    for i in range(8):
        code.extend([f"ld a0,{8*i}(s11)", f"call {block}", "add s8,s8,a0"])
    return code


def slide(d):
    # Subtract every departure before adding the arrivals.
    code = [f"slide{d}:", f"li a2,{d}", "mv s8,s5"]
    for i in range(-d, 0):
        code.extend([f"ld a0,{8*i}(s11)", "call compact", "sub s8,s8,a0"])
    for i in range(8-d, 8):
        code.extend([f"ld a0,{8*i}(s11)", "call compact", "add s8,s8,a0"])
    return code + ["j computed"]


def rolling_caller(mode, rows):
    if mode not in MODES or not 1 <= rows <= 4:
        raise ValueError("invalid window fixture")
    # s4 is the committed position, -99 when unseeded. s5 holds its
    # checked sum. Neither is updated during an attempt or its retry.
    init, select, save = [], [], []
    if mode != "full":
        init = ["li s4,-99"]
        select = ["lbu t0,2(s0)", "bne t0,s3,seed", "li s4,-99",
                  "seed:", "bltz s4,full", "sub t1,s2,s4"]
        save = ["mv s4,s2", "mv s5,s8"]
        if mode == "synth":
            # Check the whole period at activation, even unreachable slots.
            init += [
                "la a4,schedule", "lbu a5,0(a4)", "addi t0,a5,-1",
                "li t1,4", "bgeu t0,t1,fail", "mv t0,a5", "li t1,2",
                "validate:", "add t2,a4,t0", "lbu t2,0(t2)", "bgtu t2,t1,fail",
                "addi t0,t0,-1", "bnez t0,validate",
            ]
            select += [
                "addi t0,s3,-1", "remu t0,t0,a5", "add t0,a4,t0",
                "lbu t0,1(t0)", "bne t0,t1,full",
            ]
        if mode == "adaptive":
            # Two consecutive unsupported transitions suspend to end of row.
            init += ["li a3,0"]
            select += ["li t0,2", "bgeu a3,t0,full"]
            save += ["beqz a2,gap", "li a3,0", "j saved",
                     "gap:", "bltz s4,saved", "addi a3,a3,1", "saved:"]
        select += ["li t0,1", "beq t0,t1,slide1"]
        if mode != "adjacent":
            select += ["li t0,2", "beq t0,t1,slide2"]
        select += ["j full", *slide(1)]
        if mode != "adjacent":
            select += slide(2)

    oracle = ["li s9,0"]
    for i in range(8):
        oracle += [f"ld t0,{8*i}(s11)", "slti t0,t0,7", "add s9,s9,t0"]
    # Stack records: offset, actual stride, candidate before/after,
    # retry before/after, publication, instructions. 99 denotes absence.
    lines = [
        ".text", ".globl kernel", "kernel:", "addi sp,sp,-544",
        "la s0,rows", f"li s1,{rows}",
        "row:", "rdinstret s7", "li s3,0", "li s6,0", "mv s10,sp",
        "lbu t0,0(s0)", "li t1,64", "bgtu t0,t1,fail",
        "lbu t0,1(s0)", "addi t0,t0,-1", "li t1,8", "bgeu t0,t1,fail", *init,
        "window:", "add t0,s0,s3", "lbu s2,8(t0)", "addi t0,s2,8",
        "lbu t1,0(s0)", "bgtu t0,t1,fail",
        "slli s11,s2,3", "add s11,s0,s11", "addi s11,s11,16",
        *oracle, "li a2,0", *select,
        "full:", *scan("compact"),
        "computed:", "sd s2,0(s10)", "sd a2,8(s10)", "sd s8,16(s10)",
        "li t0,99", "sd t0,32(s10)", "sd t0,40(s10)", "sd t0,48(s10)",
        "lbu t0,3(s0)", "bne t0,s3,compare", "xori s8,s8,1",
        "compare:", "sd s8,24(s10)", "beq s8,s9,commit",
        "addi s6,s6,1", *scan("original"), "sd s8,32(s10)",
        "lbu t0,4(s0)", "li t1,2", "bne t0,t1,recheck", "xori s8,s8,1",
        "recheck:", "sd s8,40(s10)", "bne s8,s9,refuse",
        "commit:", *save, "sd s8,48(s10)", "addi s3,s3,1",
        "rdinstret t1", "sub t2,t1,s7", "sd t2,56(s10)", "mv s7,t1",
        "addi s10,s10,64", "lbu t0,1(s0)", "bltu s3,t0,window",
        "li s4,0", "j report",
        "refuse:", "li s4,-99", "rdinstret t1", "sub t2,t1,s7", "sd t2,56(s10)",
        "addi s10,s10,64",
        "report:", "mv a0,s3", "li a1,32", "call number",
        "mv a0,s6", "li a1,32", "call number", "mv s5,sp",
        "field:", "ld a0,0(s5)", "addi s5,s5,8", "li a1,32",
        "bne s5,s10,write", "li a1,10",
        "write:", "call number", "bne s5,s10,field", "bnez s4,fail",
        f"addi s0,s0,{ROW_BYTES}", "addi s1,s1,-1", "bnez s1,row",
        *console(512),
    ]
    return "\n".join(lines) + "\n"
