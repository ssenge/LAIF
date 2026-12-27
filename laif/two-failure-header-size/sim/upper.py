"""Runs the scheme of Theorem B (README.md) under every admissible set of at most two failures.
Usage: upper.py MODE SECONDS SEED with MODE = ex4 (all digraphs on 4 nodes), ex5 (5 nodes) or chain (random networks with 1 to 4 regions).
The modes mut_cover and mut_tree change the scheme on purpose; the check then reports failed deliveries."""
import sys, time, random, itertools as I
from functools import lru_cache
def closure(adj, s):
    S={s}; q=[s]
    for x in q:
        for y in adj.get(x,()):
            if y not in S: S.add(y); q.append(y)
    return S
def fwd(A):
    d={}
    for a,b in A: d.setdefault(a,[]).append(b)
    return d
def back(A): return fwd([(b,a) for a,b in A])
def failset(A,t): return frozenset(e for e in A if t in closure(fwd(A-{e}),e[0]))
def isarb(p,V,t):
    for v in V:
        seen=set()
        while v!=t:
            if v in seen: return False
            seen.add(v); v=p[v]
    return True
def pair(A,V,t,rng):
    """random pair of in-trees sharing only non-failable arcs, by backtracking: T0 any tree, T1 needs reachability in rest"""
    fl=failset(A,t); nodes=[v for v in V if v!=t]
    out={v:[b for a,b in A if a==v] for v in nodes}
    def rec(tree,done):                       # grow T0 from t, prune if rest does not reach t
        if len(done)==len(V): return dict(tree)
        c=[(a,b) for a,b in A if a not in done and b in done]; rng.shuffle(c)
        for a,b in c:
            tree[a]=b
            rest={e for e in A if not(e in fl and tree.get(e[0])==e[1])}
            if len(closure(back(rest),t))==len(V):
                r=rec(tree,done|{a})
                if r: return r
            del tree[a]
        return None
    T0=rec({},{t}); assert T0, 'no packing'
    rest={e for e in A if not(e in fl and T0[e[0]]==e[1])}
    T1={}; done={t}
    while len(done)<len(V):
        a,b=rng.choice([(a,b) for a,b in sorted(rest) if a not in done and b in done]); T1[a]=b; done.add(a)
    assert isarb(T0,V,t) and isarb(T1,V,t) and all(T0[v]!=T1[v] or (v,T0[v]) not in fl for v in nodes)
    return T0,T1
def cover(rho):
    if rho<2: return []
    for q in range(1,40):
        k=-(-q//2); C=list(I.islice(I.combinations(range(q-1),k),rho))
        if len(C)>=rho: break
    R=[[0]*rho]+[[int(r in c) for c in C] for r in range(q-1)]
    for a,b in I.combinations(range(rho),2): assert len({(r[a],r[b]) for r in R})==4
    return R
def run(A,s,t,rng,mode,st):
    n0=len({x for e in A for x in e}|{s,t})
    V=closure(fwd(A),s)&closure(back(A),t)
    A0=frozenset(A); A=frozenset(e for e in A if e[0] in V and e[1] in V and e[0]!=t)
    fl=failset(A,t); n=len(V)
    # all simple s-t paths with fewest failable arcs -> pick random one; d by relaxation
    d={v:10**6 for v in V}; d[t]=0
    for _ in V:
        for a,b in A: d[a]=min(d[a],d[b]+((a,b) in fl))
    h=d[s]; L=lambda j:[v for v in V if d[v]==j]
    def path(x,vis):
        if x==t: return []
        c=[b for a,b in A if a==x and b not in vis and d[x]==d[b]+((a,b) in fl)]; rng.shuffle(c)
        for b in c:
            r=path(b,vis|{b})
            if r is not None: return [(x,b)]+r
    P=dict(path(s,{s})); sep=sorted((j for j in range(1,h+1) if len(L(j))==1),reverse=True)
    reg={v:sum(1 for j in sep if d[v]<=j) for v in V}; m=len(sep)
    names=sorted(set(reg.values())); col={c:k for k,c in enumerate(names)}
    idx={}; cnt={}
    for x in sorted((x for x in P if (x,P[x]) in fl),key=lambda x:d[x]):
        c=reg[x]; cnt[c]=cnt.get(c,0)+1; idx[x]=cnt[c]
    g=max(cnt.values(),default=0); T=pair(A,V,t,rng); D={(reg[x],i):pair(A-{(x,P[x])},V,t,rng) for x,i in idx.items()}
    R=cover(len(names))
    if mode=='mut_cover': R=[[0]*len(names),[1]*len(names)] if len(names)>1 else []
    if mode=='mut_region':                            # planted: wrong tree outside own region ignored, use index of another region
        idx={x:1 for x in idx}
    K=1+2*g+len(R)
    if mode not in('mut_cover',): assert K<=n+4,(K,n)
    st['max']=max(st.get('max',-9),K-n)
    def tab(v,b):
        if b==('P',): return P[v]
        if b[0]=='R': return T[R[b[1]][col[reg[v]]]][v]
        return D.get((reg[v],b[0]),(T[0],T[0]))[0 if mode=='mut_tree' else b[1]][v]
    def nxt(v,b):
        if b==('P',): return (idx[v],0)
        if b[0]=='R': return ('R',b[1]+1)
        return (b[0],1) if b[1]==0 else ('R',0)
    for r in range(3):
        for F in I.combinations(sorted(A0),r):        # failures over ALL arcs of the original graph
            G=A0-set(F); 
            if not closure(fwd(G),s)<=closure(back(G),t): continue
            st['F']=st.get('F',0)+1; v,b=s,('P',); seen=set()
            while v!=t:
                if (v,b) in seen: return ('loop',sorted(A0),F)
                seen.add((v,b))
                while (v,tab(v,b)) in F:
                    b=nxt(v,b)
                    if b[0]=='R' and b[1]>=len(R): return ('exhausted',sorted(A0),F)
                if b[0]=='R': st['R']=st.get('R',0)+1
                v=tab(v,b)
    st['rho%d'%len(names)]=st.get('rho%d'%len(names),0)+1
    return None
def chain(rng):
    A=set(); k=1; y=0; top=[]
    if rng.random()<.5:                               # nodes above s
        top=[1]; k=2
    for _ in range(rng.randint(1,4)):
        lay=[[y]]+[[k+2*i,k+2*i+1] for i in range(rng.choice((1,1,1,2,3)))]; k+=2*(len(lay)-1)
        lay.append([k]); y=k; k+=1
        for X,Y in zip(lay,lay[1:]): A|={(a,b) for a in X for b in Y if rng.random()<.95}
        A|={(a,b) for X in lay for a in X for b in X if a!=b and rng.random()<.3}
    if top: A|={(0,1),(1,0)}|{(1,rng.randrange(2,k-1))}
    for _ in range(rng.randrange(6)):
        a,b=rng.randrange(y),rng.randrange(y)
        if a>b: A.add((a,b))
    return A,0,y
if __name__=='__main__':
    mode,sec,seed=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); end=time.time()+sec; st={}; N=0
    if mode=='ex4' or mode=='ex5':
        n=int(mode[2]); arcs=[(a,b) for a in range(n-1) for b in range(n) if a!=b]
        for mask in range(1<<len(arcs)):
            A=frozenset(e for i,e in enumerate(arcs) if mask>>i&1)
            if n-1 not in closure(fwd(A),0): continue
            r=run(A,0,n-1,rng,mode,st); N+=1; assert r is None,r
            if time.time()>end: print('time cap at',mask,'of',1<<len(arcs)); break
        else: print('complete')
    else:
        bad=0
        while time.time()<end:
            A,s,t=chain(rng)
            if t not in closure(fwd(A),s): continue
            r=run(A,s,t,rng,mode,st); N+=1
            if r:
                bad+=1
                if bad==1: print('FAIL',r)
                if mode=='chain': break
        print('failed deliveries on',bad,'graphs'); assert mode!='chain' or bad==0
    print(mode,'graphs',N,st)
