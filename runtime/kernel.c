/* Single hart, fixed trusted tasks. Plans select only linked functions.
   No loader, allocator or guest network. */
typedef unsigned long U;
typedef long (*Op)(long);
extern long original(long), compact(long);
extern char stack_top[], image_end[];
static void put(char c) {
    volatile unsigned char *uart = (void *)0x10000000;
    while (!(uart[5] & 32)) {}
    uart[0] = c;
}
#ifdef CONSOLE
/* Share the UART loop across the many labels in the console image. */
__attribute__((noinline))
#endif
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
typedef struct { long value, scratch; } Registers;
extern Registers probe_original(int), probe_compact(int);
typedef struct { U pair, single; } Alerts;

/* Diagnostic calls observe a1. Production calls still require dead a1. */
__attribute__((noinline)) static Alerts probe(long expected_scratch) {
    static const int samples[]={-2147483647-1,-1,0,6,7,8,2147483647};
    Alerts totals={0};
    for(unsigned i=0;i<sizeof(samples)/sizeof(samples[0]);i++) {
        int x=samples[i];
        Registers pair=probe_original(x), single=probe_compact(x);
        long expected=x<=6;
        if(pair.value!=expected || single.value!=expected ||
           pair.scratch!=7 || single.scratch!=expected_scratch)
            return (Alerts){0};
        totals.pair+=pair.value;
        totals.single+=single.value;
    }
    return totals;
}
static int passed(Alerts a) { return a.pair==4 && a.single==4; }
#ifdef CONSOLE
/* The only nonzero monitor ID denotes the checked COUNT_LT 7 block.
   Zero is also a valid undo target, so keep a separate validity bit. */
typedef struct {
    unsigned char staged, active, previous, can_revert;
} Extension;
static Extension monitor, scheduler, rolling;
static unsigned low_events;
#endif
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
#ifdef CONSOLE
        if(veto) require(16-j->commits==(monitor.active ? 1u : 11u));
#endif
        ++j->vetoes;
        j->op=original;
        total=0;
        for(long x=-128;x<128;++x) total+=original(x);
        require(total==135);
    }
#ifdef CONSOLE
    /* Only the accepted attempt observes the pre-commit credit. */
    if(monitor.active) low_events+=compact(16-j->commits);
#endif
    j->checksum+=total;
    ++j->commits;
}
static Job jobs[2];
__attribute__((noinline)) static U run(unsigned hint, int rollback) {
    U t=counter();
    for(unsigned i=0;i<2;i++) {
        init(&jobs[i]);
        if(hint==3) jobs[i].op=compact; /* fixed best from the start */
    }
    unsigned veto_turn=10;
#ifdef CONSOLE
    low_events=0;
    /* Veto at credit 1 while monitoring so a duplicate effect is visible. */
    if(monitor.active) veto_turn=30;
#endif
    for(unsigned i=0;i<32;i++) {
        turn(&jobs[i&1],hint,rollback && i==veto_turn);
    }
    U elapsed=counter()-t;
#ifdef CONSOLE
    require(low_events==(monitor.active ? 12u : 0u));
#endif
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
static const char trial_failed[]="trial failed";
static const char *change(Extension *slot, unsigned char cmd);
#include "queues.h"

/* Between runs or at a completed dispatch. Trials have no scheduler effects.
   A failed trial leaves both the active and undo slots untouched. */
static const char *change(Extension *slot, unsigned char cmd) {
    unsigned char next;
    if(cmd=='r') {
        if(!slot->can_revert) return "refused";
        next=slot->previous;
    } else if(cmd=='-') {
        next=0;
    } else {
        if(!slot->staged) return "refused";
        next=slot->staged;
    }
    if(next==slot->active) return "refused";
    if(next) {
        if(!eligible(next,0,2)) return "refused";
        if(slot==&monitor) {
            long expected=-103;
#ifdef TEST_BAD_SCRATCH
            /* Test build only. Keep the low 32 bits and both blocks intact. */
            if(cmd=='+' && slot->can_revert) expected+=1L<<32;
#endif
            if(!passed(probe(expected))) return trial_failed;
        }
        long below=compact(6), edge=compact(7);
        if(slot==&monitor && cmd=='!') edge=1; /* simulate a failed activation probe */
        if(slot==&scheduler && !trial_schedule(cmd=='!')) return trial_failed;
        if(slot==&rolling && !trial_roll(cmd=='!')) return trial_failed;
        if(below!=1 || edge!=0) return trial_failed;
    }
    slot->previous=slot->active;
    slot->can_revert=cmd!='r';
    slot->active=next;
    if(slot==&scheduler) return next ? "scheduler on" : "scheduler off";
    if(slot==&rolling) {
        excess[0]=excess[1]=0;
        return next ? "rolling on" : "rolling off";
    }
    return next ? "monitor on" : "monitor off";
}

/* Charge command handling, excluding the wait for each UART byte. */
static unsigned char receive(void) {
    volatile unsigned char *uart=(void *)0x10000000;
    while (!(uart[5] & 1)) {}
    return uart[0];
}
static unsigned char argument(U *start) {
    U wait=counter();
    unsigned char c=receive();
    *start+=counter()-wait;
    return c;
}
static const char *stage(Extension *slot, U *start) {
    const char *suffix=slot==&monitor ? " v1 COUNT_LT 7" :
        slot==&scheduler ? " v1 FAIR 2" : " v1 ROLL 8";
    unsigned pos=0;
    for(;;) {
        unsigned char c=argument(start);
        if(c=='\r' || c=='\n') {
            int valid=suffix && !suffix[pos];
            if(valid) slot->staged=1;
            return valid ? "staged" : "refused";
        }
        /* Saturate on mismatch and consume the whole line, including
           command-looking suffixes. No proposal bytes are retained. */
        if(suffix && suffix[pos] && c==suffix[pos]) ++pos;
        else suffix=0;
    }
}
/* The lifecycle replay requires an active option and consumes its undo. */
static const char *compare_windows(unsigned char profile, unsigned char mode) {
    unsigned plan, fault=WINDOWS;
    if(mode>='0' && mode<='9') {
        mode="fabiewr?kn"[mode-'0'];
        fault=WINDOWS-1;
    } else if(mode=='x' || mode=='h' || mode=='z') {
        mode=mode=='x' ? 'o' : mode=='h' ? 'v' : 'y';
        fault=WINDOWS-1;
    } else if(mode>='A' && mode<='Z') {
        mode+='a'-'A';
        fault=7;
    }
    switch(mode) {
    case 'f': plan=FULL; break;
    case 'a': plan=ROLL_A; break;
    case 'b': plan=ROLL_B; break;
    case 'i': plan=BOTH; break;
    case 'e': plan=BOTH|TWO; break;
    case 'o': plan=ROLL_A|TWO; break;
    case 'v': plan=ROLL_B|TWO; break;
    case 'y':
        if(!rolling.active || profile=='l') return "refused";
        plan=LEARN|TWO;
        if(excess[0]<=REUSE_LIMIT) plan|=ROLL_A;
        if(excess[1]<=REUSE_LIMIT) plan|=ROLL_B;
        break;
    case 'k': plan=BOTH|TWO|BITS; break;
    case 's':
        if(profile!='l' || fault!=WINDOWS || !rolling.active) return "refused";
        plan=BOTH|TWO|BITS|ADAPT|STALE;
        break;
    case 'n': plan=rolling.active ? BOTH|TWO|BITS|ADAPT : FULL; break;
    case 'w': plan=rolling.active ? BOTH|ADAPT : FULL; break;
    case 'r': plan=rolling.active ? BOTH|TWO|ADAPT : FULL; break;
    default: return "refused";
    }
    if(profile=='l' && mode!='f' && plan==FULL) return "refused";
    run_queues(4,fault,profile,plan);
    return 0;
}
static void console(void) {
#ifndef TEST_BAD_RETRY
    /* The diagnostic image spends the menu space on the refusal record. */
    say("b base / h hot / f fixed / v,V veto hot,fixed / q quit\n"
        "a v1 COUNT_LT 7 + Enter / + enable / - disable / r revert / ! fail trial\n"
        "s v1 FAIR 2 + Enter / E enable / D disable / R revert / T fail trial\n"
        "w queues / 1,2,4 fixed / W,J,K,L same with final credit veto\n"
        "c v1 ROLL 8 + Enter / C enable / X disable / U revert / Z fail trial\n"
        "d dense,g doubles,m mixed,p phases,t isolated,u paired,j jumps + policy key\n"
        "l phases yield at 12 / active w,r,n run X12 Z14 U16 / ls stale n at C\n"
        "f full,a A,b B,i both,e both strides,w adaptive,r adaptive both strides\n"
        "k fixed bits,n adaptive bits / fixed quantum 4\n"
        "o,v both strides A,B / y learn next plan (active, except l) / x,h,z veto P\n"
        "uppercase corrupts H / 012345689 for fabiewrkn corrupt P\n");
#endif
    for (;;) {
        say("> ");
        unsigned char cmd=receive();
        U start=counter();
        const char *result=0;
        unsigned char mode=0;
        Extension *slot=&monitor;
        if (cmd=='q') { say("bye\n"); finish(0x5555); }
        if(cmd=='\r' || cmd=='\n') continue;
        if(cmd=='a' || cmd=='s' || cmd=='c') {
            if(cmd=='s') slot=&scheduler;
            if(cmd=='c') slot=&rolling;
            result=stage(slot,&start);
        } else if(cmd=='+' || cmd=='-' || cmd=='r' || cmd=='!') {
            result=change(slot,cmd);
        } else if(cmd=='E' || cmd=='D' || cmd=='R' || cmd=='T') {
            slot=&scheduler;
            result=change(slot,cmd=='E' ? '+' : cmd=='D' ? '-' : cmd=='R' ? 'r' : '!');
        } else if(cmd=='w' || cmd=='W' || cmd=='1' || cmd=='2' || cmd=='4' ||
                  cmd=='J' || cmd=='K' || cmd=='L') {
            slot=&scheduler;
            unsigned fixed=cmd=='w' || cmd=='W' ? !scheduler.active :
                cmd=='1' || cmd=='J' ? 1 : cmd=='2' || cmd=='K' ? 2 : 4;
            int veto=cmd=='W' || cmd=='J' || cmd=='K' || cmd=='L';
            run_queues(fixed,veto ? WINDOWS-1 : WINDOWS,0,FULL);
        } else if(cmd=='C' || cmd=='X' || cmd=='U' || cmd=='Z') {
            slot=&rolling;
            result=change(slot,cmd=='C' ? '+' : cmd=='X' ? '-' : cmd=='U' ? 'r' : '!');
        } else if(cmd=='d' || cmd=='g' || cmd=='m' || cmd=='p' || cmd=='t' || cmd=='u' || cmd=='j' || cmd=='l') {
            slot=&rolling;
            mode=argument(&start);
#ifdef TEST_BAD_RETRY
            test_start=start;
#endif
            result=compare_windows(cmd,mode);
        } else if(cmd=='b' || cmd=='h' || cmd=='v' || cmd=='f' || cmd=='V') {
            unsigned plan=cmd=='b' ? 0 : (cmd=='f' || cmd=='V' ? 3 : 1);
            run(plan,cmd=='v' || cmd=='V');
        } else {
            result="unknown";
        }
        U cost=counter()-start;
        if(result) {
            say(result);
        } else if(slot==&scheduler || slot==&rolling) {
            show_queues(cmd,mode);
        } else {
            put(cmd);
            say(" checksum="); num(jobs[0].checksum+jobs[1].checksum);
            say(" vetoes="); num(jobs[0].vetoes);
            say(" low="); num(low_events);
            say(" commits="); num(jobs[0].commits+jobs[1].commits);
        }
        say(" active="); num(slot->active);
        say(" staged="); num(slot->staged);
        say(" undo="); num(slot->can_revert);
        say(" retired="); num(cost);
        put('\n');
    }
}
#endif
void kernel(void) {
    say("Sloprove OS / RV64\nimage="); num((U)image_end-0x80000000);
    say(" reserved="); num((U)stack_top-0x80000000);
    require(!eligible(1,1,2) && !eligible(1,0,1) && !eligible(2,0,2));
    require(original(-2147483648L)==1 && compact(2147483647L)==0);
    require(compact(6)==1 && compact(7)==0);
    U start=counter();
    Alerts a=probe(-103);
    require(passed(a));
    U elapsed=counter()-start;
    say("\nprobe pair="); num(a.pair); say(" single="); num(a.single);
    say(" retired="); num(elapsed);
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
