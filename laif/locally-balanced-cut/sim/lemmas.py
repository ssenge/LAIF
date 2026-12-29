# Checks of Lemmas 1, 2 and 3 of the proof (boundary, volume growth, sequences) on small graphs with hubs, minimal sets by brute force.
import itertools, random, math, sys
from collections import deque
def rnd_graph(n, rng, hub):
    E=set()
    if hub:  # hubs joined to many, plus sparse rest
        for h in range(hub):
            for v in range(n):
                if v!=h and rng.random()<0.85: E.add((min(h,v),max(h,v)))
    for u in range(n):
        for v in range(u+1,n):
            if rng.random()<0.25: E.add((u,v))
    adj=[set() for _ in range(n)]
    for u,v in E: adj[u].add(v); adj[v].add(u)
    keep=[v for v in range(n) if adj[v]]
    return adj if len(keep)==n else None
def phi(adj,l): return sum(1 for u in range(len(adj)) for v in adj[u] if u<v and l[u]==l[v])
def best(adj,l,A):  # Imp(A, l, l*_A) and l*_A
    b=0; bl=l
    for m in range(1,1<<len(A)):
        l2=list(l)
        for i,a in enumerate(A):
            if m>>i&1: l2[a]^=1
        d=phi(adj,l)-phi(adj,l2)
        if d>b: b,bl=d,l2
    return b,bl
def vol(adj,A): return sum(len(adj[a]) for a in A)
def dist_from(adj,s):
    d={s:0};q=deque([s])
    while q:
        u=q.popleft()
        for w in adj[u]:
            if w not in d: d[w]=d[u]+1;q.append(w)
    return d
def subsets(S):
    S=list(S)
    for r in range(1,len(S)+1):
        yield from itertools.combinations(S,r)
def IR(adj,l,A): return best(adj,l,A)[0]/vol(adj,A)
def minimal(adj,l,S):
    x=IR(adj,l,S)
    return x>0 and all(IR(adj,l,B)<=x+1e-12 for B in subsets(S))
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
c1=c2=c3=0
for trial in range(60):
    n=rng.randint(5,8); adj=rnd_graph(n,rng,rng.randint(0,2))
    if adj is None: continue
    l=[rng.randint(0,1) for _ in range(n)]
    # L1
    for _ in range(5):
        S=[v for v in range(n) if rng.random()<0.6] or [0]
        B=[v for v in S if rng.random()<0.5]; A=[v for v in S if v not in B]
        eab=sum(1 for a in A for b in B if b in adj[a])
        assert best(adj,l,S)[0] <= best(adj,l,A)[0]+best(adj,l,B)[0]+2*eab; c1+=1
    # L2 on minimal sets
    mins=[S for S in subsets(range(n)) if minimal(adj,l,S)]
    for S in mins:
        x=IR(adj,l,S)
        for v in S:
            dv=dist_from(adj,v)
            for de in (0.02,0.1,0.3,0.9*x):
                if de>=x: continue
                C=lambda i:[u for u in S if dv.get(u,10**9)<=i]
                k=1
                while not vol(adj,C(k))<=(1+de/2)*vol(adj,C(k-1)): k+=1
                A=C(k-1)
                assert IR(adj,l,A)>=x-de-1e-12,(S,v,de)
                assert k-1 <= 2*math.log(max(2,2*sum(map(len,adj))/2+0))/math.log(1+de/2)+1e-9
                c2+=1
    # L3: build beta-improving sequence of minimal sets with random diameter-free choice
    beta=rng.choice([0.05,0.15,0.3]); seq=[]; cur=list(l)
    for _ in range(12):
        cand=[S for S in subsets(range(n)) if len(S)<=3 and minimal(adj,cur,S) and IR(adj,cur,S)>=beta]
        if not cand: break
        S=rng.choice(cand); _,nl=best(adj,cur,S); seq.append((S,nl)); cur=nl
    h=len(seq)
    for de in (0.01,0.05,0.9*beta):
        K=beta-de+1
        H=[[m for m in range(h) if m!=i and any(b==a or b in adj[a] for a in seq[i][0] for b in seq[m][0])] for i in range(h)]
        for j in range(h):
            def ball(i):
                d={j:0};q=deque([j])
                while q:
                    u=q.popleft()
                    for w in H[u]:
                        if w not in d: d[w]=d[u]+1;q.append(w)
                return sorted(m for m in d if d[m]<=i)
            w=lambda I: sum(vol(adj,seq[m][0]) for m in I)
            k=0
            while not (w(ball(k+1))-w(ball(k)) < (de/K)*w(ball(k))): k+=1
            Aset=ball(k+1); f=list(l)
            for m in Aset:
                for a in seq[m][0]: f[a]=seq[m][1][a]
            Ah=sorted({a for m in Aset for a in seq[m][0]})
            imp=phi(adj,l)-phi(adj,f)
            assert imp >= (beta-de)*vol(adj,Ah)-1e-9,(trial,j,de,imp,vol(adj,Ah))
            c3+=1
print("H edges avg",sum(map(len,H))/max(1,h)) if h else None
print("ok L1",c1,"L2",c2,"L3",c3)
