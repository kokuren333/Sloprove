"""Generate the trusted, disposable RV64IM test caller for runtime/boot.S.

Only the host's test mode and bounded dimensions select instructions.
Plans and samples are always separate read-only data. No model code.
"""
ROWS_BYTES = 8 * 65


def profile():
    # Eight visit counters on the stack. Check every observed call.
    return [
        "rdinstret s7",
        *(f"sd zero,{8*i}(sp)" for i in range(8)),
        "row:", "ld s2,0(s0)", "addi t0,s2,-1", "li t1,8", "bgeu t0,t1,fail",
        "li s11,0",
        "visit:", "slli t0,s11,3", "add t1,s0,t0", "ld a0,8(t1)",
        "slti s9,a0,7", "call original", "bne a0,s9,fail",
        "slli t0,s11,3", "add t1,sp,t0", "ld t2,0(t1)",
        "addi t2,t2,1", "sd t2,0(t1)",
        "addi s11,s11,1", "bltu s11,s2,visit",
        f"addi s0,s0,{ROWS_BYTES}", "addi s1,s1,-1", "bnez s1,row",
        "rdinstret a0", "sub a0,a0,s7", "li a1,32", "call number",
        "li s3,8", "mv s4,sp", "j report",
    ]


def activate():
    return [
        "la t0,plan", "lbu t1,0(t0)", "addi t2,t1,-1",
        "li t3,8", "bgeu t2,t3,fail",
        "slot:", "add t2,t0,t1", "lbu t3,0(t2)", "li t4,1", "bltu t4,t3,fail",
        "addi t1,t1,-1", "bnez t1,slot",
        "li a0,6", "call compact", "li t0,1", "bne a0,t0,fail",
        "li a0,7", "call compact", "bnez a0,fail",
    ]


def dispatch(mode, audit):
    mark = ["li t0,1", "sll t0,t0,s11", "or s10,s10,t0"] if audit else []
    if mode == "reference":
        return ["call original"]
    if mode == "compact":
        return [*mark, "call compact"]
    if mode == "memo":
        # Only the two exact linked blocks are callable. They leave t1
        # (oracle) and a2..a4 (valid, full key, result) untouched.
        # The audit mask records attempted hits, including a vetoed hit.
        return [
            "bnez s4,pair", "beqz a2,miss", "bne a0,a3,miss",
            *mark, "mv a0,a4", "bne a0,t1,bad_bit", "j counted",
            "miss:", "li a2,0", "mv a3,a0", "call compact",
            "bne a0,t1,bad_bit", "mv a4,a0", "li a2,1", "j counted",
            "pair:", "call original", "counted:",
        ]
    if mode == "hot":
        select = ["beqz s3,pair"]
    elif mode == "periodic":
        select = [
            "la t0,plan", "lbu t1,0(t0)", "remu t1,s11,t1",
            "add t0,t0,t1", "lbu t1,1(t0)", "beqz t1,pair",
        ]
    else:
        raise ValueError("unknown fixture")
    return ["bnez s4,pair", *select, *mark, "call compact", "j counted",
            "pair:", "call original", "counted:"]


def event(tag, *registers):
    # Diagnostic UART only. number clobbers a0, a1 and t0..t3.
    lines = [f"li a0,{tag}", "li a1,32", "call number"]
    for i, reg in enumerate(registers, 1):
        separator = 10 if i == len(registers) else 32
        lines.extend([f"mv a0,{reg}", f"li a1,{separator}", "call number"])
    return lines


def batches(mode, runs, audit, fault, probe):
    # s0/s1 row pointer and rows left, s2 length. s3..s6 persist across
    # batches (commits, disabled, retries, total). s7 starts the interval.
    # s8..s11 private result, independent oracle, audit mask and index.
    load = ["slli t0,s11,3", "add t0,s0,t0", "ld a0,8(t0)"]
    memo = mode == "memo"
    invalidate = ["li a2,0"] if memo else []
    before_items = []
    corrupt = "xori s8,s8,1"
    candidate = [f"li t0,{fault}", "bne s3,t0,compare", corrupt]
    retry = []
    mismatch = "fail"
    committed = []
    done = [
        "mv a0,s3", "li a1,32", "call number",
        "mv a0,s4", "li a1,32", "call number",
        f"li s3,{4*runs}", "mv s4,sp",
    ]
    if probe:
        # Record completed private passes before comparing, including the
        # unmodified retry in the single-fault control. Probe timings
        # include UART and are never exported as benchmark measurements.
        candidate = [] if memo or probe == "clean" else [
            f"li t0,{fault}", "bne s3,t0,compare", "mv t4,s8", corrupt,
            *event(1, "s3", "s11", "s10", "t4", "s8"),
        ]
        retry = [
            "mv t4,s8", *([corrupt] if probe == "compound" else []),
            *event(2, "s3", "s11", "t4", "s8"),
        ]
        mismatch = "refused"
        state = ("s3", "s6", "s5", "s4")
        if memo:
            state += ("a2",)
            # Clean control resets the warm entry before batch four.
            # Fault controls flip the retained bit before batch three.
            before_items = (["li t0,3", "bne s3,t0,item", *invalidate]
                            if probe == "clean" else [
                                f"li t0,{fault}", "bne s3,t0,item",
                                "mv t4,a4", "xori a4,a4,1",
                                *event(6, "s3", "a2", "a3", "t4", "a4"),
                            ])
        committed = event(3, *state, "s10")
        done = [*event(4, *state), "li t0,0x5555", "j finish",
                "refused:", *event(5, *state), "j fail"]
    # An invalid bit must veto even if two errors would cancel in the
    # sum. Finish only the oracle, then retry the entire row once.
    tail = [
        "j compare", "bad_bit:", *invalidate,
        *(event(7, "s3", "s11", "s10", "a2", "a4") if probe else []),
        "rest:", "addi s11,s11,1", "bgeu s11,s2,rollback",
        *load, "slti t1,a0,7", "add s9,s9,t1", "j rest",
    ] if memo else []
    return [
        "row:", "rdinstret s7",
        "ld s2,0(s0)", "addi t0,s2,-1", "li t1,64", "bgeu t0,t1,fail",
        "li s3,0", "li s4,0", "li s5,0", "li s6,0", *invalidate,
        *(activate() if mode == "periodic" else []),
        "batch:", "li s8,0", "li s9,0", "li s10,0", "li s11,0",
        *before_items,
        "item:", *load, "slti t1,a0,7", "add s9,s9,t1",
        *dispatch(mode, audit), "add s8,s8,a0",
        "addi s11,s11,1", "bltu s11,s2,item",
        # The benchmark faults on batch three. A single-shot control
        # faults on its only batch. Never publish the corrupted sum.
        *candidate, *tail,
        "compare:", "beq s8,s9,commit",
        *(["rollback:", *invalidate] if memo else []),
        "addi s5,s5,1", "li s4,1", "li s8,0", "li s11,0",
        "retry:", *load, "call original", "add s8,s8,a0",
        "addi s11,s11,1", "bltu s11,s2,retry", *retry, f"bne s8,s9,{mismatch}",
        "commit:", "add s6,s6,s8", "slli t0,s3,5", "add t0,sp,t0",
        "addi s3,s3,1", "sd s10,8(t0)", "sd s6,16(t0)", "sd s5,24(t0)",
        "rdinstret t1", "sub t2,t1,s7", "sd t2,0(t0)", "mv s7,t1",
        *committed, f"li t0,{runs}", "bltu s3,t0,batch", *done,
    ]


def caller(mode, rows, runs, audit, inject, probe=""):
    if not 1 <= rows <= 4 or runs not in (1, 4) or (inject and runs != 1):
        raise ValueError("invalid fixture dimensions")
    body = profile() if mode == "profile" else batches(mode, runs, audit, 0 if inject else 2, probe)
    # 128 bytes for counters, 32 bytes for unsigned decimal output.
    lines = [
        ".text", ".globl kernel", "kernel:", "addi sp,sp,-160",
        "la s0,rows", f"li s1,{rows}", *body,
        "report:", "ld a0,0(s4)", "addi s4,s4,8", "addi s3,s3,-1",
        "li a1,32", "bnez s3,print", "li a1,10",
        "print:", "call number", "bnez s3,report",
        *([] if mode == "profile" else
          [f"addi s0,s0,{ROWS_BYTES}", "addi s1,s1,-1", "bnez s1,row"]),
        *console(128),
    ]
    return "\n".join(lines) + "\n"


def console(buffer):
    return [
        "li t0,0x5555", "j finish", "fail:", "li t0,0x13333",
        "finish:", "li t1,0x100000", "sw t0,0(t1)", "j finish",
        "number:", f"addi t0,sp,{buffer}", "sb a1,0(t0)", "mv t1,t0", "li t2,10",
        "digit:", "remu t3,a0,t2", "divu a0,a0,t2", "addi t3,t3,48",
        "addi t1,t1,1", "sb t3,0(t1)", "bnez a0,digit",
        "li t2,0x10000000",
        "ready:", "lbu t3,5(t2)", "andi t3,t3,32", "beqz t3,ready",
        "lbu t3,0(t1)", "sb t3,0(t2)", "addi t1,t1,-1", "bgeu t1,t0,ready", "ret",
    ]
