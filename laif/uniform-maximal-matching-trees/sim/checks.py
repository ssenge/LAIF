"""Checks for the maximal-matching version:
(a) tree DP (messages (y,x,z)) = exhaustive count of maximal matchings; port data as virtual children = brute force;
(b) sharpness of Lemma 1 (bare path attains 2, window 4 unbounded, pinned vertices inside a window break it);
(c) decay on random spines with random side trees (pinned ports inside) and arbitrary bottom messages;
(d) exactness of the sampler of Theorem 2 on random small trees with random decompositions (exact rationals)."""
import numpy as np, itertools, random, math
from fractions import Fraction as F
from functools import reduce
from collections import Counter
rng=np.random.default_rng(5); random.seed(5)
TAU=3-2*2**.5
PIN={'m':(1,0,0),'f':(0,1,1),'r':(0,1,0)}   # external matched / free / p must be matched inside
def msg(ch):
    """children messages (y,x,z) -> own message (y,x,z).
    y: weight if the parent edge is in M; x: parent edge not in M and parent matched elsewhere;
    z: parent edge not in M and parent unmatched."""
    X=reduce(lambda a,b:a*b,[c[1] for c in ch],1); Z=reduce(lambda a,b:a*b,[c[2] for c in ch],1)
    A=sum(ch[i][0]*reduce(lambda a,b:a*b,[ch[j][1] for j in range(len(ch)) if j!=i],1) for i in range(len(ch)))
    return (X, A+Z, A)
def rand_tree(n): return [(i,random.randrange(i)) for i in range(1,n)]
def adjl(n,E):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    return adj
def is_mm(n,E,S,ext=None):   # S: set of edge indices; ext: dict vertex->pin value
    ext=ext or {}
    deg=[0]*n
    for i in S:
        a,b=E[i]; deg[a]+=1; deg[b]+=1
    for v,p in ext.items():
        if p=='m': deg[v]+=1
    if max(deg)>1: return False
    if any(p=='r' and deg[v]==0 for v,p in ext.items()): return False
    return all(deg[a] or deg[b] for i,(a,b) in enumerate(E) if i not in S)
def count_bf(n,E,ext=None):
    return sum(is_mm(n,E,{i for i in range(len(E)) if mask>>i&1},ext) for mask in range(1<<len(E)))
def count_dp(n,E,ext=None,root=0):
    ext=ext or {}; adj=adjl(n,E)
    def rec(v,par):
        ch=[rec(c,v) for c in adj[v] if c!=par]+([PIN[ext[v]]] if v in ext else [])
        return msg(ch)
    y,x,z=rec(root,-1); return x
# (a)
for _ in range(300):
    n=random.randint(1,13); E=rand_tree(n)
    ext={v:random.choice('mfr') for v in random.sample(range(n),random.randint(0,min(3,n)))}
    assert count_dp(n,E)==count_bf(n,E)
    assert count_dp(n,E,ext,root=random.randrange(n))==count_bf(n,E,ext)
    # law of the data of one port p = its own message (K rooted at p, p unpinned): m <-> y, f <-> x, r <-> z
    p=random.randrange(n); e2={v:c for v,c in ext.items() if v!=p}; adj=adjl(n,E)
    def rec(v,par): return msg([rec(c,v) for c in adj[v] if c!=par]+([PIN[e2[v]]] if v in e2 else []))
    u=rec(p,-1)
    for k,val in enumerate('mfr'): assert u[[0,1,2][k]]==count_bf(n,E,{**e2,p:val})
print('(a) DP = enumeration on 300 random trees, with and without pins; port law = message')
# (b)
def N(s,r): return np.array([[0,1,0],[1,s,r],[1,s,0]],float)
def cr(P):
    R=[i for i in range(3) if P[i].sum()>0]; C=[k for k in range(3) if P[:,k].sum()>0]
    best=1.0
    for i,j in itertools.permutations(R,2):
        for k,l in itertools.permutations(C,2):
            if P[i,l]*P[j,k]==0: return np.inf
            best=max(best,P[i,k]*P[j,l]/(P[i,l]*P[j,k]))
    return best
mp=np.linalg.matrix_power
assert abs(cr(mp(N(0,1),5))-2)<1e-12 and cr(mp(N(0,1),4))==np.inf
assert cr(mp(N(0,0),9))==np.inf                       # r-pinned vertices (sig=rho=0): forced perfect matching, no decay
assert cr(N(0,1)@N(0,1)@N(0,0)@N(0,1)@N(0,1))>2      # one irregular inner vertex breaks the window bound
for _ in range(20000):
    P=np.eye(3)
    for i in range(5):
        r=rng.random()**rng.choice([1,8]); e=rng.random()**rng.choice([1,8])*rng.choice([1,100])
        P=P@N((0 if i==0 else 1-r)+e, r)
    assert cr(P)<=2+1e-9
print('(b) sharpness ok')
# (c)
def side(d,pinp=0.2):
    ch=[] if d==0 or random.random()<.3 else [side(d-1,pinp) for _ in range(random.randint(1,3))]
    if random.random()<pinp: ch.append(PIN[random.choice('mfr')])   # a port somewhere in the side tree
    v=msg(ch); s=sum(v)
    if s==0: return side(d,pinp)                                     # infeasible pinned side tree: resample
    return tuple(c/s for c in v)
def dH(x,y):
    s=[i for i in range(3) if x[i]>0 or y[i]>0]
    if any(x[i]==0 or y[i]==0 for i in s): return np.inf
    r=[math.log(x[i]/y[i]) for i in s]; return max(r)-min(r)
worst=0; used=0
for _ in range(500):
    ell=random.randint(5,35)
    sides=[[side(3) for _ in range(random.randint(0,3))] for _ in range(ell)]
    x=tuple(rng.random(3)); y=list(rng.random(3)); y[rng.integers(3)]=0; y=tuple(y)   # arbitrary bottom messages
    for i in reversed(range(ell)):
        x=msg([x]+sides[i]); y=msg([y]+sides[i]); sx,sy=sum(x),sum(y)
        if sx==0 or sy==0: break
        x=tuple(c/sx for c in x); y=tuple(c/sy for c in y)
    else: pass
    if sum(x)==0 or sum(y)==0 or i>0: continue
    used+=1; d=dH(x,y); b=math.log(2)*TAU**(ell//5-1)
    assert d<=b+1e-9,(ell,d,b); worst=max(worst,d/b)
assert used>=400
print('(c) decay ok on %d spines, worst ratio to bound %.3g'%(used,worst))
# (d) exactness of the sampler of Theorem 2
def run(n):
    E=rand_tree(n); adj=adjl(n,E); m=len(E)
    W=set(random.sample(range(n),random.randint(1,max(1,n//3))))
    groups=[]; left=set(W)
    while left:                                  # components of W in T^2: distinct groups >= 3 apart
        g={left.pop()}; ch=True
        while ch:
            ch=False
            for w in list(left):
                if any(w in adj[x] or (adj[w]&adj[x]) for x in g): g.add(w); left.discard(w); ch=True
        groups.append(g)
    seen=set(); Ks=[]
    for v in range(n):
        if v in W or v in seen: continue
        st=[v]; c={v}; seen.add(v)
        while st:
            a=st.pop()
            for b in adj[a]:
                if b not in W and b not in seen: seen.add(b); c.add(b); st.append(b)
        Ks.append(c)
    gE=[[i for i,(a,b) in enumerate(E) if a in g or b in g] for g in groups]   # group edges: inside G and boundary
    kE=[[i for i,(a,b) in enumerate(E) if a in K and b in K] for K in Ks]
    assert sorted(sum(gE,[])+sum(kE,[]))==list(range(m))
    def ok_vertex(v,S): return sum(1 for i in S if v in E[i])<=1
    def matched(v,S): return any(v in E[i] for i in S)
    def wG(gi,xg):
        S={e for e,b in zip(gE[gi],xg) if b}
        return int(all(ok_vertex(v,S) for v in groups[gi]) and
                   all(matched(a,S) or matched(b,S) for i,(a,b) in enumerate(E) if i in gE[gi] and a in W and b in W))
    att=[[gi for gi in range(len(groups)) if any(a in Ks[ki] or b in Ks[ki] for a,b in (E[e] for e in gE[gi]))] for ki in range(len(Ks))]
    doms=[list(itertools.product((0,1),repeat=len(ge))) for ge in gE]
    def fK(ki,xs):   # xs: dict gi->xg for attached groups
        S0={e for gi,xg in xs.items() for e,b in zip(gE[gi],xg) if b}; K=Ks[ki]; c=0
        for bits in itertools.product((0,1),repeat=len(kE[ki])):
            S=S0|{e for e,b in zip(kE[ki],bits) if b}
            if all(ok_vertex(v,S) for v in K) and all(matched(a,S) or matched(b,S) for (a,b) in E if a in K or b in K): c+=1
        return c
    f={}; g={}
    for ki in range(len(Ks)):
        for xa in itertools.product(*[doms[gi] for gi in att[ki]]):
            xs=dict(zip(att[ki],xa)); f[(ki,xa)]=fK(ki,xs)
            for gi,xg in xs.items(): g[(ki,gi,xg)]=g.get((ki,gi,xg),0)+f[(ki,xa)]
    q={}
    for gi in range(len(groups)):
        h={xg:wG(gi,xg)*math.prod(g[(ki,gi,xg)] for ki in range(len(Ks)) if gi in att[ki]) for xg in doms[gi]}
        Nn=sum(h.values()); q[gi]={xg:F(v,Nn) for xg,v in h.items()}
    rho=lambda ki,x: F(f[(ki,tuple(x[gi] for gi in att[ki]))], math.prod(g[(ki,gi,x[gi])] for gi in att[ki]))
    C={ki:max(F(f[(ki,xa)],math.prod(g[(ki,gi,xg)] for gi,xg in zip(att[ki],xa))) for xa in itertools.product(*[doms[gi] for gi in att[ki]])
               if all(g[(ki,gi,xg)]>0 for gi,xg in zip(att[ki],xa))) for ki in range(len(Ks))}
    out={}
    for x in itertools.product(*doms):
        pq=math.prod(q[gi][x[gi]] for gi in range(len(groups)))
        if pq==0: continue
        out[x]=pq*math.prod(rho(ki,x)/C[ki] for ki in range(len(Ks)))
    # exact target: law of x under a uniform maximal matching
    MM=[S for mask in range(1<<m) if is_mm(n,E,S:={i for i in range(m) if mask>>i&1})]
    cnt=Counter(tuple(tuple(int(e in S) for e in ge) for ge in gE) for S in MM)
    Z=sum(out.values()); tot=len(MM)
    for x in set(out)|set(cnt): assert out.get(x,0)/Z==F(cnt.get(x,0),tot),'not exact'
    return float(Z), len(groups), len(Ks)
res=[run(random.randint(5,11)) for _ in range(60)]
assert sum(1 for z,gn,kn in res if gn>=2)>=10
print('(d) exactness ok on 60 random trees/decompositions; acceptance min %.3f; cases with >=2 groups: %d'%(min(r[0] for r in res),sum(1 for r in res if r[1]>=2)))
