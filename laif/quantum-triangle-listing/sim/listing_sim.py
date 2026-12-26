# Classical stand-in for the listing algorithm: FIND is brute force; checks the invariants of Section 2.
import random, itertools, math
def tri_set(n,E):
    A=[set() for _ in range(n)]
    for a,b in E: A[a].add(b);A[b].add(a)
    return A,{tuple(sorted(T)) for a,b in E for T in [(a,b,w) for w in A[a]&A[b]]}
def run(n,E,seed,alpha_p=None):
    rnd=random.Random(seed); A,T=tri_set(n,E); t=len(T)
    if t==0: return
    p=min(1.0,t**(-1/3)); N=math.ceil(p**-3*(math.log(t+1)+8))+1
    R=set(); out=[]; iters=0; csum=0
    def adj(u,v): return v in A[u] and (min(u,v),max(u,v)) not in R
    for _ in range(N):
        S=[v for v in range(n) if rnd.random()<p]
        while True:
            f=None   # classical stand-in for FIND on G[S]\R
            for a,b in itertools.combinations(S,2):
                if adj(a,b):
                    for c in S:
                        if c>b and adj(a,c) and adj(b,c): f=(a,b,c);break
                if f:break
            if not f: break
            a,b,_=f; W=[w for w in range(n) if w not in(a,b) and adj(a,w) and adj(b,w)]
            assert len(W)>=1
            out+= [tuple(sorted((a,b,w))) for w in W]; R.add((min(a,b),max(a,b))); iters+=1; csum+=len(W)
    assert len(out)==len(set(out))          # each triangle output once
    assert set(out)<=T and iters<=t and csum==len(out)
    return len(set(out))==t, iters, t
rnd=random.Random(1)
miss=0;tot=0
for seed in range(40):
    n=24; E=set()
    kind=seed%3
    for _ in range(n*3):
        a,b=rnd.sample(range(n),2); E.add((min(a,b),max(a,b)))
    if kind==1:   # concentrated: one vertex joined to all
        for v in range(1,n): E.add((0,v))
    if kind==2:   # edge-heavy
        for v in range(2,n): E.add((0,v));E.add((1,v))
        E.add((0,1))
    r=run(n,E,seed)
    if r: tot+=1; miss+= (not r[0])
print("runs",tot,"incomplete",miss)
assert tot==40 and miss==0   # every triangle listed in all seeded runs
