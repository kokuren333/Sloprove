/* Console-only offline workload. Two immutable FIFOs of sliding windows.
   Releases depend solely on global publications, never on dispatch count. */
enum { WINDOWS=16, WIDTH=8, WORK=2*WINDOWS, GAP=2, LAST=2*(WINDOWS-1) };
static const signed char samples[2][LAST+WIDTH]={
    {-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6,
     8,9,11,127,7,-5,6,0,-1,6,-128,7,10,5,4},
    {7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127,
     -4,6,-1,5,0,-2,8,7,9,12,8,6,-7,127,-128}
};

/* Job bits select the caches. TWO accepts a second stride. ADAPT
   suspends a job after two consecutive misses until its next group. */
enum { FULL=0, ROLL_A=1, ROLL_B=2, BOTH=3, TWO=4, ADAPT=8, BITS=16, STALE=32,
       LEARN=64 };
/* Last completed learning replay only. No count, sample or valid seed
   survives a call. Cold starts try both strides on both jobs. */
static unsigned char excess[2];
enum { REUSE_LIMIT=11 };
typedef struct {
    unsigned char adjacent, count, resume, gap, bits;
} Cache;
_Static_assert(sizeof(Cache)==5, "rolling state budget");

__attribute__((always_inline)) static inline unsigned position(
        unsigned profile, unsigned job, unsigned i) {
    switch(profile) {
    case 'g': return 2*i;
    case 'm': return job ? 2*i : i;
    case 'p': {
        unsigned first=i<8 ? i : 8;
        return i+(job ? first : i-first);
    }
    case 't': return i+(i>=4)+(i>=12);
    case 'u': return i+(i>=3)+(i>=4);
    case 'j': /* Four jumps, four adjacent starts, seven doubles. Reverse on B. */
        if(job) return i<8 ? 2*i : i+7+2*(i>11 ? i-11 : 0);
        return i<4 ? 3*i : i+8+(i>8 ? i-8 : 0);
    default: return i;
    }
}

__attribute__((noinline)) static unsigned quantum(unsigned other_depth) {
    if(!other_depth) return 4;
    return other_depth==1 ? 1 : 2;
}

static int trial_schedule(int inject) {
    /* Exercise the actual selection function before publishing the ID. */
    for(unsigned depth=0;depth<=WINDOWS;depth++) {
        unsigned q=quantum(depth);
        if(inject && depth==1) q=4;
        if(q!=(depth==0 ? 4u : depth==1 ? 1u : 2u)) return 0;
    }
    return 1;
}

static struct {
    unsigned commits, dispatches, switches, peak, at_limit, retries, low;
    unsigned slides[2], doubles[2];
    unsigned transitions[3];
    char retried, log[3*WORK+1];
} replay;

#ifdef TEST_BAD_RETRY
/* Borrow the live cursors until run_queues returns. A failed replay
   leaves either cold zeros or the previous replay in the log tail.
   Dump all bytes without inserting a terminator at the commit point. */
static const unsigned *test_next;
static U test_start;

static void field(U n) { put(' '); num(n); }

static void report_retry(unsigned candidate, unsigned rejected, unsigned pair,
                         unsigned retry, unsigned expected, const Cache *both) {
    U elapsed=counter()-test_start;
    say("retry "); put(replay.retried);
    field(replay.retries);
    field(candidate); field(rejected); field(pair); field(retry); field(expected);
    say(" commits"); field(replay.commits); field(replay.low);
    say(" excess"); field(excess[0]); field(excess[1]);
    for(unsigned j=0;j<2;j++) {
        say(" job"); field(test_next[j]);
        field(both[j].adjacent); field(both[j].count);
        field(both[j].resume); field(both[j].gap); field(both[j].bits);
        field(replay.slides[j]); field(replay.doubles[j]);
    }
    say(" retired"); field(elapsed);
    say(" log ");
    for(unsigned i=0;i<sizeof(replay.log);i++) put(replay.log[i]);
    put('\n');
}
#endif

static unsigned count_window(const signed char *xs, Op op) {
    unsigned total=0;
#pragma clang loop unroll(full)
    for(unsigned i=0;i<WIDTH;i++) total+=op(xs[i]);
    return total;
}

/* xs begins exactly one sample after the committed window. */
static unsigned slide(unsigned previous, const signed char *xs) {
    unsigned rest=previous-compact(xs[-1]);
    return rest+compact(xs[WIDTH-1]);
}

/* xs begins two samples after the committed window. Keep the four
   predicate calls in the caller to avoid another register save frame. */
__attribute__((always_inline)) static inline unsigned slide_two(
        unsigned previous, const signed char *xs) {
    unsigned first=previous-compact(xs[-2]);
    unsigned rest=first-compact(xs[-1]);
    unsigned partial=rest+compact(xs[WIDTH-2]);
    return partial+compact(xs[WIDTH-1]);
}

/* Bit zero leaves first. Keep the count and byte private until both
   agree with the independent checks on the new window. */
typedef struct { unsigned count, bits; } Window;

static inline Window push_bit(Window w, signed char sample) {
    unsigned bit=compact(sample);
    return (Window){w.count-(w.bits&1)+bit, (w.bits>>1)+(bit<<7)};
}

static int trial_roll(int inject) {
    unsigned high=count_window(samples[0],compact);
    unsigned low=count_window(samples[0]+8,compact);
    unsigned down=slide(high,samples[0]+1);
    unsigned up=slide(low,samples[0]+9);
    unsigned down_two=slide_two(high,samples[0]+2);
    unsigned up_two=slide_two(low,samples[0]+10);
    if(inject) ++down_two;
    Window a=push_bit((Window){high,255},7);
    Window b=push_bit(a,6);
    return high==8 && low==0 && down==7 && up==1 && down_two==6 && up_two==2 &&
           a.count==7 && a.bits==127 && b.count==7 && b.bits==191;
}

/* Each record carries dispatch quantum (zero for continuation), stream
   and ordinal, then alert count. A retry has no public slot of its own. */
static void publish(unsigned job, unsigned ordinal, unsigned tag, int veto,
                    unsigned profile, unsigned plan, Cache *cache) {
    unsigned pos=position(profile,job,ordinal);
    require(pos<=LAST);
    const signed char *xs=&samples[job][pos];
    char id=(char)((job ? 'a' : 'A')+ordinal);
    int track=ordinal>=cache->resume;
    /* adjacent encodes the last accepted start plus one, zero means
       unseeded. Require a valid seed before either negative offset. */
    unsigned *attempts=0;
    unsigned count, expected=0, ordered=0;
    int stale=0;
    if((plan&BITS) && track) {
#pragma clang loop unroll(full)
        for(unsigned i=0;i<WIDTH;i++) {
            unsigned bit=xs[i]<=6;
            expected+=bit;
            ordered+=bit<<i;
        }
        if(cache->adjacent && pos-cache->adjacent<=1) {
            Window w={cache->count,cache->bits};
            /* After B on l, swap two retained contributions. Both counts
               still match at C, so only the ordered check can catch it. */
            if((plan&STALE) && id=='C') {
                require(w.bits==127 && w.count==7);
                w.bits^=160;
            }
            attempts=&replay.slides[job];
            if(pos!=cache->adjacent) {
                attempts=&replay.doubles[job];
                w=push_bit(w,xs[WIDTH-2]);
            }
            w=push_bit(w,xs[WIDTH-1]);
            count=w.count;
            stale=w.bits!=ordered;
        } else count=count_window(xs,compact);
    } else {
#pragma clang loop unroll(full)
        for(unsigned i=0;i<WIDTH;i++) expected+=xs[i]<=6;
        if(track && cache->adjacent && pos==cache->adjacent) {
            attempts=&replay.slides[job];
            count=slide(cache->count,xs);
        } else if(track && cache->adjacent && (plan&TWO) && pos==cache->adjacent+1u) {
            attempts=&replay.doubles[job];
            count=slide_two(cache->count,xs);
        } else count=count_window(xs,compact);
    }
    /* Rolling replays corrupt the candidate at H or P. Scheduler-only
       runs keep the explicit P veto. */
#ifdef TEST_BAD_RETRY
    unsigned candidate=count, rejected=0, pair=0;
#endif
    if(profile && veto) {
        count^=1;
        veto=0;
    }
    if(veto || count!=expected || stale) {
        ++replay.retries;
        replay.retried=id;
#ifdef TEST_BAD_RETRY
        rejected=count;
#endif
        count=count_window(xs,original);
#ifdef TEST_BAD_RETRY
        pair=count;
#ifdef TEST_FAULT_B
        if(id=='p' && profile=='p' &&
           (plan==(BOTH|TWO) || plan==(LEARN|TWO|ROLL_A)))
#else
        if(id=='P' && ((profile=='g' && plan==(BOTH|TWO)) ||
                       (profile=='p' && plan==(LEARN|TWO|ROLL_A))))
#endif
            count^=2; /* Distinguish the retry from the first low-bit error. */
#endif
    }
#ifdef TEST_BAD_RETRY
    if(count!=expected) report_retry(candidate,rejected,pair,count,expected,cache-job);
#endif
    require(count==expected);
    if(track) {
        unsigned next=pos+1;
        if(attempts) {
            *attempts|=1u<<ordinal;
            cache->gap=0;
        } else if((plan&ADAPT) && cache->adjacent) {
            if(cache->gap) {
                cache->resume=ordinal<8 ? 8 : WINDOWS;
                cache->gap=0;
                next=0; /* A suspended job must reseed on resumption. */
            } else cache->gap=1;
        }
        cache->adjacent=next;
        cache->count=count;
        cache->bits=next ? ordered : 0;
    }
    if(monitor.active) replay.low+=compact(WINDOWS-ordinal);
    U offset=3UL*replay.commits;
    replay.log[offset]=(char)('0'+tag);
    replay.log[offset+1]=id;
    replay.log[offset+2]=(char)('0'+count);
    ++replay.commits;
}

/* Only at dispatch boundaries. While off, resume=WINDOWS prevents
   even full publications from seeding either job. The failed probe
   must preserve the undo target established by the disable. */
static void transition(Cache cache[2]) {
    unsigned n=replay.commits;
    if(n!=12 && n!=14 && n!=16) return;
    U start=counter();
    if(n!=12) require(!cache[0].adjacent && !cache[1].adjacent &&
                      !cache[0].bits && !cache[1].bits &&
                      cache[0].resume==WINDOWS && cache[1].resume==WINDOWS);
    const char *status=change(&rolling,n==12 ? '-' : n==14 ? '!' : 'r');
    if(n==14) {
        require(status==trial_failed);
    } else {
        cache[0]=cache[1]=(Cache){.resume=n==12 ? WINDOWS : 0};
    }
    require(rolling.staged && rolling.active==(n==16) &&
            rolling.can_revert==(n!=16) && (n==16 || rolling.previous));
    replay.transitions[(n-12)/2]=counter()-start;
}

/* Only a trusted test build can move the fault to the other job.
   WINDOWS still means a clean replay for both jobs. */
static void run_queues(unsigned fixed, unsigned fault, unsigned profile, unsigned plan) {
#ifdef TEST_FAULT_B
    const unsigned fault_job=1;
#else
    const unsigned fault_job=0;
#endif
    int lifecycle=profile=='l';
    if(lifecycle) profile='p';
    unsigned next[2]={0,0}, released[2]={8,0};
#ifdef TEST_BAD_RETRY
    test_next=next;
#endif
    Cache cache[2]={0};
    if(!(plan&ROLL_A)) cache[0].resume=WINDOWS;
    if(!(plan&ROLL_B)) cache[1].resume=WINDOWS;
    unsigned job=0, last=0;
    replay.commits=replay.dispatches=replay.switches=0;
    replay.peak=replay.at_limit=replay.retries=replay.low=0;
    replay.slides[0]=replay.slides[1]=0;
    replay.doubles[0]=replay.doubles[1]=0;
    replay.transitions[0]=replay.transitions[1]=replay.transitions[2]=0;
    replay.retried='-';
    while(replay.commits<WORK) {
        if(next[job]==released[job]) job^=1;
        unsigned peer=job^1;
        require(next[job]<released[job] && released[job]<=WINDOWS);
        unsigned q=fixed ? fixed : quantum(released[peer]-next[peer]);
        require(q==1 || q==2 || q==4);
        ++replay.dispatches;
        replay.switches+=last!=job;
        last=job;
        /* At entry the peer was just served or was idle. A new arrival
           during this dispatch starts waiting at the next boundary. */
        unsigned wait=0;
        for(unsigned used=0;used<q && next[job]<released[job];used++) {
            if(next[peer]<released[peer]) ++wait;
            if(wait>replay.peak) replay.peak=wait;
            require(wait<=GAP && replay.commits<WORK);
            publish(job,next[job],used ? 0 : q,job==fault_job && next[job]==fault,
                    profile,plan,&cache[job]);
            ++next[job];
            switch(replay.commits) {
            case 5: released[1]=4; break;
            case 12:
                released[0]=16; released[1]=12;
                /* B still has two slots in this grant. Yield on release
                   for both the lifecycle replay and its fixed controls. */
                if(lifecycle) q=0;
                break;
            case 28: released[1]=16; break;
            }
            if(wait==GAP) {
                ++replay.at_limit;
                break;
            }
        }
        if(lifecycle && (plan&ADAPT)) transition(cache);
        job=peer;
    }
    replay.log[3*WORK]=0;
    require(next[0]==WINDOWS && next[1]==WINDOWS);
    require(replay.retries==(fault<WINDOWS || (plan&STALE)) &&
            replay.low==(monitor.active ? 12u : 0u));
    if(plan&LEARN) {
        /* For these immutable starts, sum(stride - 1) telescopes to
           the final accepted start minus its ordinal. Observe even
           when recomputing. A private retry adds no observation. */
        for(unsigned j=0;j<2;j++) {
            unsigned i=WINDOWS-1;
            unsigned extra=position(profile,j,i)-i;
            require(extra<=WINDOWS-1);
            excess[j]=extra;
        }
    }
}

static void show_queues(unsigned char cmd, unsigned char mode) {
    put(cmd);
    if(mode) {
        put(mode);
        say(" slides="); num(replay.slides[0]); put(','); num(replay.slides[1]);
        say(" doubles="); num(replay.doubles[0]); put(','); num(replay.doubles[1]);
        if(mode=='y' || mode=='Y' || mode=='z') {
            say(" excess="); num(excess[0]); put(','); num(excess[1]);
        }
        if(cmd=='l') {
            say(" X12="); num(replay.transitions[0]);
            say(" Z14="); num(replay.transitions[1]);
            say(" U16="); num(replay.transitions[2]);
        }
    }
    say(" trace="); say(replay.log);
    say(" dispatches="); num(replay.dispatches);
    say(" switches="); num(replay.switches);
    say(" gap="); num(replay.peak);
    say(" at_limit="); num(replay.at_limit);
    say(" retries="); num(replay.retries);
    say(" retried="); put(replay.retried);
    say(" low="); num(replay.low);
    say(" commits="); num(replay.commits);
}
