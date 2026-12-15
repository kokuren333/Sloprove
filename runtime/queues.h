/* Console-only offline workload. Two immutable FIFOs of sliding windows.
   Releases depend solely on global publications, never on dispatch count. */
enum { WINDOWS=16, WIDTH=8, WORK=2*WINDOWS, GAP=2, LAST=2*(WINDOWS-1) };
static const signed char samples[2][LAST+WIDTH]={
    {-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6,
     8,9,11,127,7,-5,6,0,-1,6,-128,7,10,5,4},
    {7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127,
     -4,6,-1,5,0,-2,8,7,9,12,8,6,-7,127,-128}
};

/* Fixed plans are bit sets of jobs. AUTO starts both jobs rolling and
   suspends a job after two consecutive gaps until its next group. */
enum { FULL=0, ROLL_A=1, ROLL_B=2, BOTH=3, AUTO=4 };
typedef struct {
    unsigned char adjacent, count, resume, gap;
} Cache;

static unsigned position(unsigned profile, unsigned job, unsigned i) {
    switch(profile) {
    case 'g': return 2*i;
    case 'm': return job ? 2*i : i;
    case 'p': {
        unsigned first=i<8 ? i : 8;
        return i+(job ? first : i-first);
    }
    case 't': return i+(i>=4)+(i>=12);
    case 'u': return i+(i>=3)+(i>=4);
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
    unsigned slides[2];
    char retried, log[3*WORK+1];
} replay;

static unsigned count_window(const signed char *xs, Op op) {
    unsigned total=0;
    for(unsigned i=0;i<WIDTH;i++) total+=op(xs[i]);
    return total;
}

/* xs begins exactly one sample after the committed window. */
static unsigned slide(unsigned previous, const signed char *xs) {
    unsigned rest=previous-compact(xs[-1]);
    return rest+compact(xs[WIDTH-1]);
}

static int trial_roll(int inject) {
    unsigned high=count_window(samples[0],compact);
    unsigned low=count_window(samples[0]+8,compact);
    unsigned down=slide(high,samples[0]+1);
    unsigned up=slide(low,samples[0]+9);
    if(inject) ++down;
    return high==8 && low==0 && down==7 && up==1;
}

/* Each record carries dispatch quantum (zero for continuation), stream
   and ordinal, then alert count. A retry has no public slot of its own. */
static void publish(unsigned job, unsigned ordinal, unsigned tag, int veto,
                    unsigned profile, unsigned plan, Cache *cache) {
    unsigned pos=position(profile,job,ordinal);
    require(pos<=LAST);
    const signed char *xs=&samples[job][pos];
    char id=(char)((job ? 'a' : 'A')+ordinal);
    unsigned expected=0;
    for(unsigned i=0;i<WIDTH;i++) expected+=xs[i]<=6;
    int track=ordinal>=cache->resume;
    int adjacent=track && pos && pos==cache->adjacent;
    unsigned count=adjacent ? slide(cache->count,xs) : count_window(xs,compact);
    /* Exercise the real mismatch check at H. Keep the legacy P veto. */
    if(profile && veto) {
        count^=1;
        veto=0;
    }
    if(veto || count!=expected) {
        ++replay.retries;
        replay.retried=id;
        count=count_window(xs,original);
    }
    require(count==expected);
    if(track) {
        unsigned next=pos+1;
        if(adjacent) {
            replay.slides[job]|=1u<<ordinal;
            cache->gap=0;
        } else if(plan==AUTO && cache->adjacent) {
            if(cache->gap) {
                cache->resume=ordinal<8 ? 8 : WINDOWS;
                cache->gap=0;
                next=0; /* A suspended job must reseed on resumption. */
            } else cache->gap=1;
        }
        cache->adjacent=next;
        cache->count=count;
    }
    if(monitor.active) replay.low+=compact(WINDOWS-ordinal);
    unsigned offset=3*replay.commits;
    replay.log[offset]=(char)('0'+tag);
    replay.log[offset+1]=id;
    replay.log[offset+2]=(char)('0'+count);
    ++replay.commits;
}

static void run_queues(unsigned fixed, int veto, unsigned profile, unsigned plan) {
    unsigned next[2]={0,0}, released[2]={8,0};
    Cache cache[2]={0};
    if(plan!=AUTO) {
        if(!(plan&ROLL_A)) cache[0].resume=WINDOWS;
        if(!(plan&ROLL_B)) cache[1].resume=WINDOWS;
    }
    unsigned fault=profile ? 7 : WINDOWS-1;
    unsigned job=0, last=0;
    replay.commits=replay.dispatches=replay.switches=0;
    replay.peak=replay.at_limit=replay.retries=replay.low=0;
    replay.slides[0]=replay.slides[1]=0;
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
            publish(job,next[job],used ? 0 : q,veto && !job && next[job]==fault,
                    profile,plan,&cache[job]);
            ++next[job];
            switch(replay.commits) {
            case 5: released[1]=4; break;
            case 12: released[0]=16; released[1]=12; break;
            case 28: released[1]=16; break;
            }
            if(wait==GAP) {
                ++replay.at_limit;
                break;
            }
        }
        job=peer;
    }
    replay.log[3*WORK]=0;
    require(next[0]==WINDOWS && next[1]==WINDOWS);
    require(replay.retries==(unsigned)veto && replay.low==(monitor.active ? 12u : 0u));
}

static void show_queues(unsigned char cmd, unsigned char mode) {
    put(cmd);
    if(mode) {
        put(mode);
        say(" slides="); num(replay.slides[0]); put(','); num(replay.slides[1]);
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
