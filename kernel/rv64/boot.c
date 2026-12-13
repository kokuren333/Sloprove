// QEMU virt, single hart, M-mode, no firmware. No interrupt-driven entry.
#include <lean/lean.h>
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_axiom_x2dos_AxiomVM_RV64(uint8_t);
extern uint32_t axiom_rv_receive(uint32_t);

__asm__(".section .text.boot,\"ax\"\n.globl _start\n_start:\n"
 "csrci mstatus,8\ncsrw mie,zero\nla t0,fault\ncsrw mtvec,t0\n"
 "la sp,__top\nla t0,__zero\nla t1,__end\n"
 "1: bgeu t0,t1,2f\nsd zero,0(t0)\naddi t0,t0,8\nj 1b\n"
 "2: call boot\n.balign 4\nfault: li t0,0x100000\n"
 "li t1,0x13333\nsw t1,0(t0)\n3: j 3b\n.previous");

static volatile unsigned char *const uart = (void *)0x10000000;
static void put(char c) {
    while (!(uart[5] & 32)) {}
    uart[0] = c;
}
static void line(const char *s) {
    while (*s) put(*s++);
    put('\n');
}
static _Noreturn void finish(unsigned code) {
    while (!(uart[5] & 64)) {}
    __asm__ volatile("fence iorw,iorw" ::: "memory");
    *(volatile unsigned *)0x100000 = code;
    for (;;) __asm__ volatile("wfi");
}
enum phase { COLD, BUSY, READY, CLOSED };
static volatile enum phase state;
_Noreturn void stop(const char *reason) {
    state = CLOSED;
    line("HALT");
    line(reason);
    finish(0x13333);
}
_Noreturn void boot(void) {
    if (state != COLD) stop("REENTRY");
    state = BUSY;
#ifdef LIMITED
    line("LIMITED");
#else
    line("RV64");
#endif
    lean_initialize_runtime_module();
    lean_object *r = initialize_axiom_x2dos_AxiomVM_RV64(1);
    if (!r || lean_io_result_is_error(r)) stop("INIT");
    lean_dec(r);
#ifndef LIMITED
    lean_io_mark_end_initialization();
#endif
    if (state != BUSY) stop("INIT STATE");
    state = READY;
    line("READY");
    for (unsigned left = 8; left; --left) {
        unsigned flags;
        do { flags = uart[5]; } while (!(flags & 31));
        if (flags & 30) stop("UART");
        unsigned b = uart[0];
        if (b == '.') break;
        if (state != READY) stop("CLOSED");
        unsigned v = axiom_rv_receive(b);
        if (v == 0) line("DENY");
        else if (v == 1) line("INVALID");
        else if (v == 2) line("DENY RESTORE");
        else if (v >= 100 && v < 400) {
            put('0' + v / 100);
            put(':');
            put('0' + v / 10 % 10);
            put('0' + v % 10);
            put('\n');
        } else stop("RESULT");
    }
    state = CLOSED;
    line("END");
    finish(0x5555);
}
