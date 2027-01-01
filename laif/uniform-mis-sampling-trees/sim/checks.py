"""Checks the sharpness of Lemma 1, the decay along random spines, and the exactness of the sampler of Theorem 2 on random small trees (exact rationals)."""
import numpy as np, itertools, random
from fractions import Fraction as F
rng=np.random.default_rng(3); random.seed(3)
TAU=3-2*2**.5
def M(r,t): return np.array([[0,r,r],[1,1-t,0],[0,t,0]],float)
def cr(P):  # max cross ratio over nonzero rows/cols
    R=[i for i in range(3) if P[i].sum()>0]; C=[k for k in range(3) if P[:,k].sum()>0]
    best=1.0
    for i,j in itertools.permutations(R,2):
        for k,l in itertools.permutations(C,2):
            if P[i,l]*P[j,k]==0: return np.inf
            best=max(best,P[i,k]*P[j,l]/(P[i,l]*P[j,k]))
    return best
# (a) controls: bare path attains 2 with 5 matrices; 4 matrices can be unbounded; r>1 at one inner vertex breaks it
P5=np.linalg.matrix_power(M(1,1),5); assert abs(cr(P5)-2)<1e-12
P4=np.linalg.matrix_power(M(1,1),4); assert cr(P4)==np.inf
assert cr(M(1,1)@M(1,1)@M(1,1)@M(50,1)@M(1,1))>2   # one irregular inner vertex (r=50>1)
# random regular 5-windows never exceed 2
for _ in range(20000):
    t=rng.random(5)**rng.choice([1,8]); u=rng.random(5)**rng.choice([1,8])
    P=M(1,t[0])
    for i in range(1,5): P=P@M(t[i]+(1-t[i])*u[i],t[i])
    assert cr(P)<=2+1e-9
# (b) decay on random spines with random (unpinned) side trees and arbitrary bottom messages
def combine(ch, pin=None):
    A=B1=B2=1.0
    for a,b,c in ch: A*=b+c; B1*=a+b; B2*=b
    v=np.array([A,B1-B2,B2])
    return v/v.sum()
def rtree(d):
    if d==0 or random.random()<0.3: return combine([])
    return combine([rtree(d-1) for _ in range(random.randint(1,3))])
def dH(x,y):
    s=[i for i in range(3) if x[i]>0 or y[i]>0]
    if any(x[i]==0 or y[i]==0 for i in s): return np.inf
    r=[np.log(x[i]/y[i]) for i in s]; return max(r)-min(r)
for _ in range(300):
    ell=random.randint(5,30)
    sides=[[rtree(3) for _ in range(random.randint(0,3))] for _ in range(ell)]
    x=rng.random(3); y=rng.random(3); x[rng.integers(3)]=0   # arbitrary (even degenerate) bottom messages
    for i in reversed(range(ell)): x=combine([x]+sides[i]); y=combine([y]+sides[i])
    bound=np.log(2)*TAU**(ell//5-1)
    assert dH(x,y)<=bound+1e-9, (ell,dH(x,y),bound)
print('decay checks ok')
# (c) exactness of the rejection sampler (Theorem 2) on small trees, exact rationals, random decompositions
def mis_list(n,E):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    out=[]
    for s in itertools.product((0,1),repeat=n):
        if any(s[a] and s[b] for a,b in E): continue
        if all(s[v] or any(s[u] for u in adj[v]) for v in range(n)): out.append(s)
    return out,adj
def rand_tree(n): return [(i,random.randrange(i)) for i in range(1,n)]
def comps(n,adj,W):
    seen=set(); cs=[]
    for v in range(n):
        if v in W or v in seen: continue
        st=[v]; c=set([v]); seen.add(v)
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in W and y not in seen: seen.add(y); c.add(y); st.append(y)
        cs.append(c)
    return cs
def run(n):
    E=rand_tree(n); S,adj=mis_list(n,E)
    W=set(random.sample(range(n),random.randint(1,n//3)))
    # groups: connected components of W in T^2 (so distinct groups have distance >=3, as required by the construction)
    groups=[]; left=set(W)
    while left:
        g={left.pop()}; ch=True
        while ch:
            ch=False
            for w in list(left):
                if any(w in adj[x] or (adj[w]&adj[x]) for x in g): g.add(w); left.discard(w); ch=True
        groups.append(g)
    Ks=comps(n,adj,W)
    ports=lambda g:sorted({u for w in g for u in adj[w] if u not in W})
    gvars=[sorted(g)+ports(g) for g in groups]
    # x = assignment of all group variables; enumerate over MIS-consistent pieces via brute force on configs
    def proj(s,vs): return tuple(s[v] for v in vs)
    # exact target: law of x under uniform MIS
    from collections import Counter
    # f_K(x) and w_G(x_G) computed by brute force from MIS list: f_K(x)*prod w_G = #MIS with projection x
    cnt=Counter(tuple(proj(s,v) for v in gvars) for s in S)
    # K-factor: number of completions of K given x (constraints of K vertices only)
    def fK(K,x):
        assign={}
        for vs,xv in zip(gvars,x): assign.update(dict(zip(vs,xv)))
        free=[v for v in sorted(K) if v not in assign]; c=0
        for bits in itertools.product((0,1),repeat=len(free)):
            a=dict(assign); a.update(zip(free,bits))
            if all(not(a[v] and a[u]) for v in K for u in adj[v] if u in a) and \
               all(a[v] or any(a.get(u,0) for u in adj[v]) for v in K): c+=1
        return c
    def wG(g,xg,vs):
        a=dict(zip(vs,xg))
        return int(all(not(a[v] and a[u]) for v in g for u in adj[v]) and all(a[v] or any(a[u] for u in adj[v]) for v in g))
    doms=[list(itertools.product((0,1),repeat=len(vs))) for vs in gvars]
    allx=list(itertools.product(*doms))
    f={ (ki,x):fK(K,x) for ki,K in enumerate(Ks) for x in allx}
    # attached groups of K and g_{K,G}(x_G) = sum over other coordinates
    att=[[gi for gi,vs in enumerate(gvars) if set(vs)&K] for K in Ks]
    g={}
    for ki in range(len(Ks)):
        for gi in att[ki]:
            for x in allx: g[(ki,gi,x[gi])]=g.get((ki,gi,x[gi]),0)+f[(ki,x)]
    q={}
    for gi in range(len(groups)):
        h={xg:wG(groups[gi],xg,gvars[gi])*np.prod([g[(ki,gi,xg)] for ki in range(len(Ks)) if gi in att[ki]] or [1]) for xg in doms[gi]}
        N=sum(h.values()); q[gi]={xg:F(int(v),int(N)) for xg,v in h.items()}
    C={}
    for ki in range(len(Ks)):
        vals=[F(f[(ki,x)],int(np.prod([g[(ki,gi,x[gi])] for gi in att[ki]] or [1]))) for x in allx if all(g[(ki,gi,x[gi])]>0 for gi in att[ki])]
        C[ki]=max(vals)
    out={}
    for x in allx:
        pq=np.prod([q[gi][x[gi]] for gi in range(len(groups))])
        if pq==0: continue
        acc=np.prod([F(f[(ki,x)],int(np.prod([g[(ki,gi,x[gi])] for gi in att[ki]] or [1])))/C[ki] for ki in range(len(Ks))])
        out[x]=pq*acc
    Z=sum(out.values()); tot=sum(cnt.values())
    for x in set(out)|set(cnt):
        assert out.get(x,0)/Z==F(cnt.get(x,0),tot), 'not exact'
    return float(Z)
accs=[run(random.randint(6,12)) for _ in range(40)]
print('exactness ok on 40 random trees/decompositions; acceptance min %.3f'%min(accs))
