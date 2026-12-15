/* Single hart, fixed trusted tasks. Only an index into an immutable plan
   table may change. No writable code, loader, allocator or guest network. */
typedef unsigned long U;
typedef long (*Op)(long);
extern long original(long), compact(long);
extern char stack_top[], image_end[];
static void put(char c) {
    volatile unsigned char *uart = (void *)0x10000000;
    while (!(uart[5] & 32)) {}
    uart[0] = c;
}
static void say(const char *s) { while (*s) put(*s++); }
static void num(U x) {
    char digits[20]; unsigned n=0;
    do { digits[n++]=(char)('0'+x%10); x/=10; } while(x);
    while(n) put(digits[--n]);
}
static U counter(void) {
    U x;
    __asm__ volatile("rdinstret %0" : "=r"(x) :: "memory");
    return x;
}
static void finish(unsigned code) {
    *(volatile unsigned *)0x100000=code;
    for (;;) {}
}
static void require(int ok) {
    if(!ok) { say("FAIL\n"); finish(0x13333); }
}
typedef struct {
    Op op;
    unsigned visits, commits, switches, vetoes;
    U checksum;
} Job;

static void init(Job *j) {
    j->op=original;
    j->visits=j->commits=j->switches=j->vetoes=0;
    j->checksum=0;
}
/* Each turn is an indivisible batch. The caller fixes the contract.
   A hint is data only. ID 1 is bound at build time to Lean output. */
static int eligible(unsigned hint, unsigned live, unsigned fuel) {
    return hint==1 && !live && fuel>=2;
}
static void turn(Job *j, unsigned hint, int veto) {
    if(j->visits<3) ++j->visits;
    if(j->visits==3 && j->op==original && eligible(hint,0,2) && !j->vetoes) {
        j->op=compact;
        ++j->switches;
    }
    Op f=j->op;
    U total=0;
    for(long x=-128;x<128;++x) total+=f(x);
    /* Private staging; discard before committing a vetoed batch. */
    if(veto || total!=135) {
        require(f==compact);
        ++j->vetoes;
        j->op=original;
        total=0;
        for(long x=-128;x<128;++x) total+=original(x);
        require(total==135);
    }
    j->checksum+=total;
    ++j->commits;
}
static Job jobs[2];
#ifdef CONSOLE
static Op low_credit;
static unsigned low_events;
#endif
__attribute__((noinline)) static U run(unsigned hint, int rollback) {
    U t=counter();
    for(unsigned i=0;i<2;i++) {
        init(&jobs[i]);
        if(hint==3) jobs[i].op=compact; /* fixed best from the start */
    }
#ifdef CONSOLE
    low_events=0;
#endif
    for(unsigned i=0;i<32;i++) {
#ifdef CONSOLE
        if(low_credit) low_events+=low_credit(16-jobs[i&1].commits);
#endif
        turn(&jobs[i&1],hint,rollback && i==10);
    }
    U elapsed=counter()-t;
    for(unsigned i=0;i<2;i++) {
        Job *j=&jobs[i];
        require(j->commits==16 && j->checksum==2160);
        require(j->switches==(hint==1));
        require(j->vetoes==(unsigned)(rollback && i==0));
        require(j->op==(((hint==1 || hint==3) && !j->vetoes)?compact:original));
    }
    return elapsed;
}
#ifdef CONSOLE
/* Local diagnostic console only. No shell, memory addresses or code upload.
   Every command triggers at most one fixed test batch. */
static void console(void) {
    volatile unsigned char *uart=(void *)0x10000000;
    say("b base / h hot / v veto / + monitor on / - off / q quit\n");
    for (;;) {
        say("> ");
        while (!(uart[5] & 1)) {}
        unsigned char cmd=uart[0];
        if (cmd=='q') { say("bye\n"); finish(0x5555); }
        else if (cmd=='+') { low_credit=compact; say("monitor on\n"); }
        else if (cmd=='-') { low_credit=0; say("monitor off\n"); }
        else if (cmd=='b'  || cmd=='h' || cmd=='v') {
            U retired=run(cmd!='b',cmd=='v');
            put(cmd); say(" retired="); num(retired);
            say(" checksum="); num(jobs[0].checksum+jobs[1].checksum);
            say(" vetoes="); num(jobs[0].vetoes);
            say(" low="); num(low_events);
            put('\n');
        } else say("unknown\n");
    }
}
#endif
void kernel(void) {
    say("Sloprove OS / RV64\nimage="); num((U)image_end-0x80000000);
    say(" reserved="); num((U)stack_top-0x80000000);
    require(!eligible(1,1,2) && !eligible(1,0,1) && !eligible(2,0,2));
    require(original(-2147483648L)==1 && compact(2147483647L)==0);
    require(compact(6)==1 && compact(7)==0);
    U base=run(0,0), hot=run(1,0), retry=run(1,1);
    run(2,0);
    U fixed=run(3,0);
    say("\nbase="); num(base); say(" hot="); num(hot);
    say(" rollback="); num(retry); say(" fixed="); num(fixed);
    say("\njobs=2 commits=32 checksum=4320 hot_switches=2 vetoes=1 invalid=refused\n");
    say("PASS\n");
#ifdef CONSOLE
    console();
#else
    finish(0x5555);
#endif
}
