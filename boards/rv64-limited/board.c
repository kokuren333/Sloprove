#include <lean/lean.h>
extern lean_object*initialize_Probe(uint8_t);
extern uint32_t probe(uint32_t,uint32_t);
extern size_t footprint;
#ifdef HOST
extern int puts(const char*);
extern _Noreturn void exit(int);
void event(const char*s){puts(s);}
static _Noreturn void finish(int code){exit(code);}
#else
__asm__(".section .text.boot,\"ax\"\n.globl _start\n_start:\n"
 "csrw mie,zero\nla sp,__top\nla t0,fault\ncsrw mtvec,t0\n"
 "la t0,__zero\nla t1,__end\n1: bgeu t0,t1,2f\nsd zero,0(t0)\naddi t0,t0,8\nj 1b\n"
 "2: call experiment\n.balign 4\nfault: li t0,0x100000\nli t1,0x13333\nsw t1,0(t0)\n3: j 3b\n.previous");
static void send(char c){
 volatile unsigned char*u=(void*)0x10000000;
 while(!(u[5]&32)){}
 u[0]=c;
}
void event(const char*s){while(*s)send(*s++);send('\n');}
static _Noreturn void finish(int code){
 while(!(*(volatile unsigned char*)0x10000005&64)){}
 __asm__ volatile("fence iorw,iorw":::"memory");
 *(volatile unsigned*)0x100000=code?0x13333:0x5555;
 for(;;)__asm__ volatile("wfi");
}
#endif
static volatile unsigned state;
_Noreturn void stop(const char*s){state=3;event("HALT");event(s);finish(1);}
static void run(unsigned id,unsigned arg,const char*input,const char*result){
 if(state!=2)stop("CLOSED");
 event(input);
 if(probe(id,arg)!=id)stop("RESULT");
 event(result);
}
#ifdef HOST
int main(void)
#else
_Noreturn void experiment(void)
#endif
{
 if(state)stop("REENTRY");
 state=1;event("BOOT");
 lean_object*r=initialize_Probe(1);
 if(lean_io_result_is_error(r)||state!=1)stop("INIT");
 lean_dec(r);
 state=2;event("READY");
 event("NO_INPUT");event("IDLE");
 run(1,1,"ADD 1 2","DONE 3 USED 3");
 run(2,1,"BOOL true","DENY TYPE");
 run(3,20,"INT 20","DENY WEIGHT");
 run(4,2,"SNAPSHOT capacity=2","DENY RESTORE");
 char line[]="ARENA 00000";
 size_t n=footprint;
 for(int j=10;j>=6;j--){line[j]+=n%10;n/=10;}
 event(line);event("END");finish(0);
}
