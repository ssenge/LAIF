"""Exact checks on small graphs of the steps in PROOFS_UNIFORM_START.md."""
import itertools, math, numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(1)
def graph(n,E):
    A=np.zeros((n,n)); 
    for a,b in E: A[a,b]=A[b,a]=1
    return A
def cubic(n):
    while True:
        p=rng.permutation(3*n)//3; E=[tuple(p[i:i+2]) for i in range(0,3*n,2)]
        if all(a!=b for a,b in E) and len({frozenset(e) for e in E})==len(E): return graph(n,E)
def states(n,q): return np.array(list(itertools.product(range(q),repeat=n)))
def gen(A,q,th):
    n=len(A); P=A/A.sum(1,keepdims=True); X=states(n,q); N=len(X); pw=q**np.arange(n-1,-1,-1)
    L=np.zeros((N,N)); I=np.arange(N)
    for v in range(n):
        for c in range(q): np.add.at(L,(I,I+(c-X[:,v])*pw[v]),th/q)
        for w in range(n):
            if P[v,w]: np.add.at(L,(I,I+(X[:,w]-X[:,v])*pw[v]),(1-th)*P[v,w])
    L[I,I]-=n
    assert abs(L.sum(1)).max()<1e-9
    return P,X,L,pw
def kgen(P,k,th):
    """k ordered walkers, killed on collision, extra killing k*theta."""
    n=len(P); T=list(itertools.permutations(range(n),k)); ix={t:i for i,t in enumerate(T)}
    G=-k*np.eye(len(T))
    for t,i in ix.items():
        for j in range(k):
            for w in np.nonzero(P[t[j]])[0]:
                s=t[:j]+(int(w),)+t[j+1:]
                if s in ix: G[i,ix[s]]+=(1-th)*P[t[j],w]
    return T,ix,G
def stat(L):
    N=len(L); M=np.vstack([L.T,np.ones(N)]); return np.linalg.lstsq(M,np.r_[np.zeros(N),1],rcond=None)[0]

graphs={'path5':graph(5,[(i,i+1) for i in range(4)]),'star5':graph(5,[(0,i) for i in range(1,5)]),
 'cycle6':graph(6,[(i,(i+1)%6) for i in range(6)]),'K4':graph(4,itertools.combinations(range(4),2)),
 'tree6':graph(6,[(0,1),(0,2),(0,3),(1,4),(1,5)]),'cubic8':cubic(8),'K33':graph(6,[(i,j) for i in range(3) for j in range(3,6)])}

# 1. commutator identity (walkers, jumps, births), random h and random mean-zero C
def commutator(A,q,th):
    P,X,L,pw=gen(A,q,th); n=len(A); h=rng.normal(size=len(X)); Lh=L@h; idx=lambda x:int(np.dot(x,pw))
    def put(x,S,y):
        x=x.copy(); x[list(S)]=y; return x
    for k in (1,2,3):
        S=tuple(int(a) for a in rng.choice(n,k,replace=False)); C=rng.normal(size=(q,)*k)
        for j in range(k): C=C-C.mean(axis=j,keepdims=True)
        ys=list(itertools.product(range(q),repeat=k))
        hS=np.array([[h[idx(put(x,S,y))] for y in ys] for x in X])      # h(x^{S<-y})
        c=np.array([C[y] for y in ys])
        for xi in rng.choice(len(X),5):
            x=X[xi]; lhs=sum(c[m]*Lh[idx(put(x,S,y))] for m,y in enumerate(ys))-(L@(hS@c))[xi]
            rhs=-k*(hS[xi]@c)
            for j,v in enumerate(S):
                for u in range(n):
                    if u in S or not P[u,v]: continue
                    r=(1-th)*P[u,v]; b=x[v]
                    for m,y in enumerate(ys):
                        y=list(y); z=y[j]
                        S2=S[:j]+(u,)+S[j+1:]; rhs+=r*c[m]*h[idx(put(x,S2,y))]
                        for s1,a1 in ((1,z),(-1,b)):
                            for s2,a2 in ((1,z),(-1,b)):
                                x2=put(x,S,y); x2[u]=a1; x2[v]=a2; rhs+=r*c[m]*s1*s2*h[idx(x2)]
            assert abs(lhs-rhs)<1e-9*(1+abs(lhs)),(k,lhs,rhs)
for nm in ('path5','star5','K4'): commutator(graphs[nm],3 if nm!='star5' else 2,.3)
print('1 commutator identity ok')

# 2. one birth costs sqrt(Delta): ||Q^{k+1}_r B_ij w|| <= sqrt(Delta) ||Q^k_r w||
worst=0
for nm,A in graphs.items():
    if len(A)>6: continue
    deg=A.sum(1); P=A/deg[:,None]; D=deg.max()
    for k in (2,3):
        if k+1>len(A): continue
        T,ix,G=kgen(P,k,0); T1,ix1,G1=kgen(P,k+1,0)
        p=np.array([np.prod(deg[list(t)]) for t in T]); p1=np.array([np.prod(deg[list(t)]) for t in T1])
        for r in (0,.3,2,6):
            Q,Q1=expm(r*G),expm(r*G1)
            for _ in range(3):
                w=rng.random(len(T))**6
                for i,j in itertools.permutations(range(k+1),2):
                    b=np.array([P[t[i],t[j]]*w[ix[t[:i]+t[i+1:]]] for t in T1])
                    R=math.sqrt((p1*(Q1@b)**2).sum()/(D*(p*(Q@w)**2).sum())); worst=max(worst,R); assert R<=1+1e-9
print('2 birth norm ok, largest ratio',round(worst,3))

# 3-5. mixing quantities
for nm,A in graphs.items():
  for q,th in ((2,.15),(2,.5),(3,.3)):
    n=len(A)
    if q**n>800: continue
    P,X,L,pw=gen(A,q,th); deg=A.sum(1); D=deg.max(); mu=stat(L); N=len(X)
    T,ix,G=kgen(P,2,th); pi=np.array([deg[a]*deg[b] for a,b in T])
    w0=np.array([(1-th)*(q-1)*(P[a,b]+P[b,a]) for a,b in T])
    phi=np.eye(q)[X]-1/q                                     # states x sites x colours
    pair=np.array([(phi[:,a]*phi[:,b]).sum(1) for a,b in T])  # pairs x states
    K=pair@mu; U=np.ones(N)/N
    assert np.allclose(K,-np.linalg.solve(G,w0)/q)            # K = (1/q) int w
    hiU=0; lo=9; slack=9
    f=(rng.random(N)<.5)*2.-1
    for t in (1,1.5,2.5,4,6):
        Pt=expm(t*L); w=expm(t*G)@w0; a=math.sqrt((pi*w*w).sum())
        hiU=max(hiU,abs(U@Pt-mu).sum()/2/a)
        gapU=K-pair@(U@Pt); assert (gapU>=.43/q*w-1e-12).all()
        psi=np.einsum('xy,yvc->xvc',Pt,phi); m=(deg[None,:]*(psi**2).sum(2)).sum(1)
        gap=(pi*w)@(K[:,None]-pair@Pt.T)                     # mean under mu minus mean from x0, all x0
        assert (gap>=(pi*w)@gapU-a*m-1e-10).all(); slack=min(slack,(gap/((pi*w)@gapU)).min())
        # 4. level bound at the uniform start: sum_{|S|=k}|coef|^2 <= Delta^k e^{-k th t}
        if q==2:
            h=Pt@f; chi=1-2*X
            for k in (1,2,3):
                s=sum((h*chi[:,list(S)].prod(1)).mean()**2 for S in itertools.combinations(range(n),k))
                assert s<=D**k*math.exp(-k*th*t)
        # semigroup facts on a(t)
        w2=expm((t+.7)*G)@w0; a2=math.sqrt((pi*w2*w2).sum())
        assert math.exp(-1.4)*a<=a2<=math.exp(-1.4*th)*a
    print(f'{nm:7} q={q} th={th}: max D_U(t)/a(t) = {hiU:.3f}; min over x0,t of gap(x0)/gap(U) = {slack:.3f}')
print('3-5 ok')
# 6. exponent on the d-regular tree: Dirichlet balls have top eigenvalue -> 2 sqrt(d-1)/d
d=3
for R in (5,20,80):
    M=np.zeros((R+1,R+1)); M[0,1]=M[1,0]=1/math.sqrt(d)
    for i in range(1,R): M[i,i+1]=M[i+1,i]=math.sqrt(d-1)/d
    e=np.linalg.eigvalsh(M)[-1]; assert e<2*math.sqrt(d-1)/d; print('6 R',R,round(e,5),'limit',round(2*math.sqrt(d-1)/d,5))
