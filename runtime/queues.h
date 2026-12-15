/* Console-only offline workload. Two immutable FIFOs of sliding windows.
   Releases depend solely on global publications, never on dispatch count. */
enum { WINDOWS=16, WIDTH=8, WORK=2*WINDOWS, GAP=2 };
static const signed char samples[2][WINDOWS+WIDTH-1]={
    {-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6},
    {7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127}
};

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
    char retried, log[3*WORK+1];
} replay;

static unsigned count_window(const signed char *xs, Op op) {
    unsigned total=0;
    for(unsigned i=0;i<WIDTH;i++) total+=op(xs[i]);
    return total;
}

/* Each record carries dispatch quantum (zero for continuation), stream
   and ordinal, then alert count. A retry has no public slot of its own. */
static void publish(unsigned job, unsigned ordinal, unsigned tag, int veto) {
    const signed char *xs=&samples[job][ordinal];
    char id=(char)((job ? 'a' : 'A')+ordinal);
    unsigned expected=0;
    for(unsigned i=0;i<WIDTH;i++) expected+=xs[i]<=6;
    unsigned count=count_window(xs,compact);
    if(veto || count!=expected) {
        ++replay.retries;
        replay.retried=id;
        count=count_window(xs,original);
    }
    require(count==expected);
    if(monitor.active) replay.low+=compact(WINDOWS-ordinal);
    unsigned offset=3*replay.commits;
    replay.log[offset]=(char)('0'+tag);
    replay.log[offset+1]=id;
    replay.log[offset+2]=(char)('0'+count);
    ++replay.commits;
}

static void run_queues(unsigned fixed, int veto) {
    unsigned next[2]={0,0}, released[2]={8,0};
    unsigned job=0, last=0;
    replay.commits=replay.dispatches=replay.switches=0;
    replay.peak=replay.at_limit=replay.retries=replay.low=0;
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
            publish(job,next[job],used ? 0 : q,veto && !job && next[job]==WINDOWS-1);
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

static void show_queues(unsigned char cmd) {
    put(cmd);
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
