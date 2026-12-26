import sys,itertools,time
from functools import lru_cache
from fractions import Fraction as F
M,n,H=map(int,sys.argv[1:4]);sys.setrecursionlimit(10**5)
T=[(s,o) for s in range(1,M) for o in range(1,M-s+1)]
def fit(run):
    return all(sum(v+d for v,r in run if r>d)<=M for d in range(max([r for _,r in run],default=0)))
step=lambda run:tuple(sorted((v+1,r-1) for v,r in run if r>1))
@lru_cache(None)
def subs(run,pend):   # feasible start sets -> (newrun after round, newpend, sum of (o))
    out=set()
    for k in range(len(pend)+1):
        for c in set(itertools.combinations(pend,k)):
            rr=run+tuple((s+1,o) for s,o in c)
            if fit(rr):
                p=list(pend)
                for x in c:p.remove(x)
                out.add((step(rr),tuple(p),sum(o for _,o in c)))
    return tuple(out)
@lru_cache(None)
def off(run,pend,fut): # min remaining flow: each pending costs 1 per waiting round, o at start; fut=((dt,job),..)
    if not pend and not fut:return 0
    now=[j for d,j in fut if d==0]
    if now:return off(run,tuple(sorted(pend+tuple(now))),tuple((d,j) for d,j in fut if d>0))
    return min(c+len(p)+off(r,p,tuple((d-1,j) for d,j in fut)) for r,p,c in subs(run,pend) if (r,p)!=((),pend) or fut or run)
@lru_cache(None)
def adv(t,run,pend,h,cost):
    k=n-len(h);best=F(0)
    if k==0:return F(cost+off(run,pend,()),off((),(),h))
    for m in range(0,k+1):
        if t==0 and m==0: continue
        if t==H and m<k: continue
        for c in itertools.combinations_with_replacement(T,m):
            h2=tuple(sorted(h+tuple((t,j) for j in c)));p=tuple(sorted(pend+c))
            if m==k: v=F(cost+off(run,p,()),off((),(),h2))
            else: v=min(adv(t+1,r,q,h2,cost+a+len(q)) for r,q,a in subs(run,p))
            if v>best:best=v
    return best
t0=time.time();print('M',M,'n',n,'H',H,'R>=',adv(0,(),(),(),0),float(adv(0,(),(),(),0)),round(time.time()-t0,1),'s',flush=True)
