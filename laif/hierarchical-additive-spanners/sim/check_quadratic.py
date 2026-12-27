# Section 2: graphs with spacing s = 1 and s = 2 (the page uses s = 2)
import random, itertools
from collections import deque
def build(M,L,s):
    N=2*s*(L-1)+1
    A=[('a',i) for i in range(M)]; B=[('b',i) for i in range(L)]
    C=[('c',i) for i in range(L)]; D=[('d',i) for i in range(M)]
    E={}
    def add(u,v,l): E[frozenset((u,v))]=l
    for a in A:
        for b in B: add(a,b,1)
    for d in D:
        for c in C: add(c,d,1)
    for i in range(N): add(('p',i),('p',i+1),1)
    for l in range(L):
        add(B[l],('p',s*l),l+1); add(C[l],('p',N-s*l),l+1)
    V=A+B+C+D+[('p',i) for i in range(N+1)]
    assert len(V)==2*M+2*(s+1)*L-2*s+2
    return V,E,A,B,C,D,N
def adj(V,edges):
    g={v:[] for v in V}
    for e in edges:
        u,v=tuple(e); g[u].append(v); g[v].append(u)
    return g
def bfs(g,s):
    d={s:0}; q=deque([s])
    while q:
        u=q.popleft()
        for v in g[u]:
            if v not in d: d[v]=d[u]+1; q.append(v)
    return d
def err(V,E,H,L):
    worst=0
    for l in range(1,L+1):
        g=adj(V,[e for e in E if E[e]<=l]); h=adj(V,[e for e in H if E[e]<=l])
        for u in V:
            dg=bfs(g,u); dh=bfs(h,u)
            for v,x in dg.items(): worst=max(worst,dh.get(v,10**9)-x)
    return worst
f=lambda u,v:frozenset((u,v))
def side(E,A,B,C,D): return [e for e in E if {u[0] for u in e} in ({'a','b'},{'c','d'})]
# 1. end facts, all on/off patterns of one a and one d (all other edges kept: monotone)
for s in (1,2):
    for L in (1,2,3,4,5):
        V,E,A,B,C,D,N=build(3,L,s); a,d=A[0],D[0]
        best={2:10**9,3:10**9}
        for bits in itertools.product((0,1),repeat=2*L):
            X,Y=bits[:L],bits[L:]
            H=set(E)-{f(a,B[l]) for l in range(L) if not X[l]}-{f(C[l],d) for l in range(L) if not Y[l]}
            errs=[]
            for l in range(L):
                g=adj(V,[e for e in E if E[e]<=l+1]); h=adj(V,[e for e in H if E[e]<=l+1])
                w=bfs(g,a)[d]; assert w==N-2*s*l+4
                errs.append(bfs(h,a).get(d,10**9)-w)
                if s==2 and not X[l] and not Y[l]: assert errs[-1]>=4
            for beta in best:
                if max(errs)<=beta: best[beta]=min(best[beta],sum(bits))
        if s==2: assert best[3]==max(2,L) and best[2]==max(2,L)   # 2 = connectivity
        elif L==1: assert best=={2:2,3:2}
        else: assert best[2]==L and best[3]==max(2,(L+1)//2), (L,best)   # 2 = connectivity
# 2. sparse spanners: beta=4 (s=1,2) and the half-level one (s=1, beta=3), all pairs, all levels
for M,L in ((4,4),(5,7),(7,3),(8,10)):
    for s in (1,2,3):
        V,E,A,B,C,D,N=build(M,L,s)
        S=set(side(E,A,B,C,D))
        stars={f(A[0],b) for b in B}|{f(a,B[0]) for a in A}|{f(c,D[0]) for c in C}|{f(C[0],d) for d in D}
        H0=(set(E)-S)|stars
        assert err(V,E,H0,L)==4
        if s==1:
            H=H0|{f(a,B[l]) for a in A for l in range(0,L,2)}
            assert err(V,E,H,L)<=3
# 3. random greedy minimal spanners never go below the proved bounds
rng=random.Random(1); low={}
for M,L in ((3,3),(4,4),(5,3)):
    for s,beta,bound in ((2,3,M*L),(1,2,M*L),(1,3,M*((L+1)//2))):
        V,E,A,B,C,D,N=build(M,L,s)
        for t in range(3):
            H=set(E); order=sorted(side(E,A,B,C,D),key=lambda e:sorted(e)); rng.shuffle(order)
            for e in order:
                H.remove(e)
                if err(V,E,H,L)>beta: H.add(e)
            k=len([e for e in H if e in set(order)])
            assert k>=bound,(M,L,s,beta,k)
            low[M,L,s,beta]=min(k,low.get((M,L,s,beta),10**9))
for k,v in low.items(): print("M,L,s,beta",k,"greedy min",v)
print("all asserts passed")
