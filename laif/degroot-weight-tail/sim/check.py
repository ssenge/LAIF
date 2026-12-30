"""Numerical checks for proofs/PROOFS.md. Asserts only; fixed seeds."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
rng=np.random.default_rng(1)
def graph(n,edges):
    A=np.zeros((n,n))
    for a,b in edges: A[a,b]=A[b,a]=1
    d=A.sum(1); return A/d[:,None],d
def rand_graph(n):
    e=[(i,i+1) for i in range(n-1)]+[tuple(rng.choice(n,2,replace=False)) for _ in range(n//3)]
    return graph(n,e)
# --- generators of the exponential functionals (Lemmas 2,3,4,5), many shapes of f in [0,1]
def shapes(n,P):
    f=np.zeros(n); f[n//2]=1
    k=rng.integers(5)
    if k==0: f=rng.random(n)
    if k==1: f=rng.random(n)**8
    if k==2:                                   # one held vertex, others relaxed
        for _ in range(rng.integers(1,400)): f=P@f; f[n//2]=1
    if k==3:
        for _ in range(rng.integers(1,60)): f=P@f
    if k==4: f=(rng.random(n)<.2)*1.
    return f*rng.choice([1,1,.3])
w1=w3=-9e9; w2=9e9; nbig=0
for _ in range(6000):
    n=int(rng.integers(6,150)); P,pi=rand_graph(n); D=pi.max()
    f=shapes(n,P); l=f-P@f
    # exact change of N and E under a ring at v
    dN=pi*(-2*f*l+l*l); dE=-pi*l*l*(1+np.diag(P)); E=(pi*f*l).sum(); N=(pi*f*f).sum()
    v=rng.integers(n); g=f.copy(); g[v]-=l[v]
    assert abs((pi*g*(g-P@g)).sum()-E-dE[v])<1e-9 and abs((pi*g*g).sum()-N-dN[v])<1e-9
    if E<1e-12: continue
    a=1/(50*D); w1=max(w1,np.expm1(a*dN+2*a*dE).sum())
    K=N; z=K*(1/np.maximum(E+dE,1e-300)-1/E); w2=min(w2,(-np.expm1(-z)).sum())
    K=N*rng.choice([1,1.5,4]); beta=max(1600*D,28*K)
    a=20/beta*10**rng.uniform(0,5); b=beta*a*a
    nbig+=((b*pi*l*l)>1/16).any(); w3=max(w3,np.expm1(a*dN+b*dE).sum())
    lam=10**rng.uniform(-3,0); G=np.linalg.inv((1+lam)*np.eye(n)-P)
    assert (f*f<=np.diag(G)/pi*(E+lam*N)+1e-9).all()
print("Lemma2 max drift",w1,"| Lemma3 min decay rate",w2,"| Lemma5 max drift",w3,"cases with big vertices",nbig)
assert w1<=1e-12 and w2>=1-np.exp(-1)-1e-9 and w3<=1e-12
# --- hitting-mass bound: sum pi h_n <= (2n+1) pi_v/Gamma_n
for _ in range(100):
    n=int(rng.integers(6,60)); P,pi=rand_graph(n); v=rng.integers(n); T=int(rng.integers(1,80))
    h=np.zeros(n); h[v]=1; Q=np.eye(n); Gam=1.
    for k in range(T):
        h=P@h; h[v]=1; Q=Q@P; Gam+=Q[v,v]
    assert (pi*h).sum()<=(2*T+1)*pi[v]/Gam+1e-9
# --- counterexample: path of S edges - root of binary tree (n vertices) - path of n vertices; o = left end
def tree(d,S=3):
    n=2**(d+1)-1; r=0; E=[(i,2*i+c) for i in range(2**d-1) for c in (1,2)]
    L=[r]+list(range(n,n+S)); R=[r]+list(range(n+S,2*n+S)); E+=list(zip(L,L[1:]))+list(zip(R,R[1:]))
    m=2*n+S; i=np.array([a for a,b in E]+[b for a,b in E]); j=np.array([b for a,b in E]+[a for a,b in E])
    A=sp.csr_matrix((np.ones(len(i)),(i,j)),(m,m)); deg=np.asarray(A.sum(1)).ravel()
    return n,L[-1],(sp.diags(1/deg)@A).tocsr()
for d in (5,6,7,8):
    n,o,P=tree(d); m=P.shape[0]; tau=n*n/1600*16   # same scaling, larger constant (tests kappa=1/100)
    A=(P.T-sp.eye(m)).tocsc(); x=np.zeros(m); x[o]=1
    x=sl.expm_multiply(A,x*1.0*1,start=0,stop=tau,num=2)[-1]; inT=x[:n].sum()
    H=P.tolil(); H[0,:]=0; H[0,0]=1; y=sl.expm_multiply((H.tocsr().T-sp.eye(m)).tocsc()*(8*n),x)
    # exact mean hitting time of the root from a leaf
    sub=(sp.eye(n-1)-P[1:n,1:n]).tocsc(); hit=sl.spsolve(sub,np.ones(n-1)).max(); assert hit<=2*n
    print(f"n={n} t={tau+8*n:.0f} mass in tree {inT:.3f} free P(X=root) {x[0]:.4f} after hold 8n: E m(root)={y[0]:.3f} max hit/n={hit/n:.2f}")
    if d>=7: assert y[0]>.5
# --- quenched run: one clock realisation on the d=6 graph, hold on the last 8n
n,o,P=tree(6); m=P.shape[0]; D=P.toarray(); x=np.zeros(m); x[o]=1; t0=n*n/100
for v in rng.integers(m,size=rng.poisson(m*t0)): a=x[v]; x[v]=0; x+=a*D[v]
b4=x.max()
for v in rng.integers(1,m,size=rng.poisson((m-1)*8*n)): a=x[v]; x[v]=0; x+=a*D[v]
print("quenched: max mass before hold",round(b4,3),"root after hold",round(x[0],3)); assert abs(x.sum()-1)<1e-9
