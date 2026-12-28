# Exact search over all vector sequences. State = set of ALL reachable signed sums whose prefixes stay in box |.|<=T/q (bitmask).
# Only exact duplicates are merged (no pruning, no symmetry). Empty state at threshold T <=> some sequence has value >= (T+1)/q.
import sys,time
q=int(sys.argv[1]); maxlen=int(sys.argv[2]); lim=float(sys.argv[3]); t0=time.time()
V=[(i,j) for i in range(-q,q+1) for j in range(-q,q+1) if 0<abs(i)+abs(j)<=q and (i,j)>(0,0)]
def run(T):
    W=2*(T+q)+1; o=T+q   # padding q avoids wraparound
    pos=lambda x,y:(x+o)*W+(y+o)
    box=sum(1<<pos(x,y) for x in range(-T,T+1) for y in range(-T,T+1))
    sh=[i*W+j for i,j in V]
    level={1<<pos(0,0):()}; seen=set(level); tot=1
    for L in range(1,maxlen+1):
        new={}
        for R,h in level.items():
            if time.time()-t0>lim: return ('TIME',L-1,tot)
            for k,s in enumerate(sh):
                N=((R<<s)|(R>>s))&box if s>=0 else ((R>>-s)|(R<<-s))&box
                if not N: return ('EMPTY',L,[V[i] for i in h]+[V[k]])
                if N not in seen: seen.add(N); new[N]=h+(k,)
        level=new; tot+=len(new)
        if not level: return ('CLOSED: no sequence of ANY length',L,tot)
    return ('none up to length',maxlen,tot)
top=(3*q)//2
print('q',q,'T=3q/2 floor',top,'->',run(top),flush=True)
for T in range(top-1,q-1,-1):
    r=run(T); print('  threshold',T,'/',q,r,flush=True)
    if r[0]=='EMPTY': print('  => value >=',T+1,'/',q,'=',(T+1)/q); break
