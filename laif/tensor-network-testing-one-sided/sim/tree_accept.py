# Acceptance identity on trees: ||prod_e P_e psi^{(x)N}||^2 == E prod_e f(w_e) for classical tree states
# (edge letters, site-factor law p ~ prod_v phi_v), any order of the cut projectors.
import numpy as np, itertools as it, math, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def lds(seq):  # longest strictly decreasing subsequence
    best=[1]*len(seq)
    for i in range(len(seq)):
        for j in range(i):
            if seq[j]>seq[i]: best[i]=max(best[i],best[j]+1)
    return max(best) if seq else 0
def f(w,r): perms=list(it.permutations(w)); return sum(lds(p)<=r for p in perms)/len(perms)
def sign(p): return np.linalg.det(np.eye(len(p))[list(p)])
def coeffs(N,r):  # P_{<=r} as sum over permutations, N<=3 only
    P=list(it.permutations(range(N)))
    if r==1: return [(p,1/len(P)) for p in P]
    if r>=N: return [(tuple(range(N)),1.0)]
    assert N==3 and r==2; return [(p,(1.0 if p==(0,1,2) else 0.0)-sign(p)/6) for p in P]
def run(edges,alph,N,r,orders):
    n=1+max(max(e) for e in edges); inc=[[k for k,e in enumerate(edges) if v in e] for v in range(n)]
    phi=[rng.random([alph[k] for k in inc[v]])+0.05 for v in range(n)]
    X=list(it.product(*[range(a) for a in alph])); p=np.array([np.prod([phi[v][tuple(x[k] for k in inc[v])] for v in range(n)]) for x in X]); p/=p.sum()
    dims=[int(np.prod([alph[k] for k in inc[v]])) for v in range(n)]
    psi=np.zeros(dims)
    for x,px in zip(X,p): psi[tuple(np.ravel_multi_index(tuple(x[k] for k in inc[v]),[alph[k] for k in inc[v]]) for v in range(n))]=np.sqrt(px)
    T=psi
    for _ in range(N-1): T=np.multiply.outer(T,psi)   # axes: copy-major (c,v)
    root=0; par={0:None}; order=[0]
    for v in order:
        for (a,b) in edges:
            for u,w in ((a,b),(b,a)):
                if u==v and w not in par: par[w]=v; order.append(w)
    def subtree(e):
        a,b=edges[e]; c=b if par.get(b)==a else a; S={c}; ch=True
        while ch:
            ch=False
            for w,pw in par.items():
                if pw in S and w not in S: S.add(w); ch=True
        return S
    C=coeffs(N,r); exp=sum(px*0 for px in p)
    # exact E prod_e f over N iid copies
    for idx in it.product(range(len(X)),repeat=N):
        pr=np.prod([p[i] for i in idx]); exp+=pr*np.prod([f(tuple(X[i][e] for i in idx),r) for e in range(len(edges))])
    out=[]
    for od in orders:
        S=T
        for e in od:
            sub=subtree(e); acc=np.zeros_like(S)
            for perm,cf in C:
                if cf==0: continue
                ax=[ (perm[c]*n+v if v in sub else c*n+v) for c in range(N) for v in range(n)]
                acc+=cf*np.transpose(S,ax)
            S=acc
        out.append(float(np.sum(S**2)))
    return exp,out
cases=[("star3",[(0,1),(0,2),(0,3)],[2,2,2],2,1),("star3",[(0,1),(0,2),(0,3)],[2,2,2],3,1),
       ("spider5",[(0,1),(1,2),(0,3),(0,4)],[2,2,2,2],2,1),("star3 r2",[(0,1),(0,2),(0,3)],[3,2,2],3,2)]
for name,edges,alph,N,r in cases:
    m=len(edges); ods=[list(range(m)),list(range(m))[::-1],list(rng.permutation(m))]
    e,o=run(edges,alph,N,r,ods); print(f"{name} N={N} r={r}: E prod f = {e:.10f}  brute (3 orders) = {[round(v,10) for v in o]}")
    assert all(abs(v-e)<1e-9 for v in o)
print("ok")
