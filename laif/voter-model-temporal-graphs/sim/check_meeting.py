"""Sanity checks: band inequality, gap >= phi/(2n), exact meeting time * phi / n."""
import numpy as np, itertools, math
rng=np.random.default_rng(1)
def phi(A):
    n=len(A); d=A.sum(1); M=d.sum(); best=9.
    X=((np.arange(1,2**n-1)[:,None]>>np.arange(n))&1).astype(float)
    v=X@d; ok=v<=M/2; X=X[ok]; v=v[ok]
    return ((v-np.einsum('ij,ij->i',X@A,X))/v).min()
def conn(A):
    return (np.linalg.matrix_power(A+np.eye(len(A)),len(A))>0).all()
def lazy(A): return .5*np.eye(len(A))+.5*A/A.sum(1)[:,None]
def meet(A):
    n=len(A);P=lazy(A);K=np.kron(P,P);off=[i*n+j for i in range(n) for j in range(n) if i!=j]
    return np.linalg.solve(np.eye(len(off))-K[np.ix_(off,off)],np.ones(len(off))).max()
def rg(n):
    while 1:
        w=rng.random(n)**rng.choice([.3,1,3]); A=np.triu(rng.random((n,n))<np.outer(w,w)*rng.choice([1,2]),1).astype(float);A+=A.T
        if A.sum(1).min()>0 and conn(A): return A
def bar(k,L):
    n=2*k+L;A=np.zeros((n,n));A[:k,:k]=A[-k:,-k:]=1
    for i in range(k-1,k+L): A[i,i+1]=A[i+1,i]=1
    np.fill_diagonal(A,0);return A
def band(A,f,a,b):
    n=len(A);u,v=np.nonzero(np.triu(A));g=np.clip(f,a,b);E=((g[u]-g[v])**2).sum()
    lev=np.unique(np.r_[f[(f>a)&(f<=b)],b]); c=min((((f[u]>=l)!=(f[v]>=l)).sum()) for l in lev)
    if c==0: return np.inf
    N=max(1,((f>=a)&(f<=b)).sum()); return E/((b-a)**2*c*min(1,math.sqrt(c)/N))
wb=np.inf
for _ in range(20000):
    n=rng.integers(4,40);A=rg(n);f=rng.random(n)*3
    if rng.random()<.7:                       # smooth f to approach the worst case
        P=lazy(A)
        f=np.linalg.matrix_power(P,int(rng.integers(1,30)))@f
        f=(f-f.min())/(np.ptp(f)+1e-12)*3
    wb=min(wb,band(A,f,1.,2.))
print("band ratio min",wb,"(lemma: >= 1/1000)"); assert wb>=1e-3
G=[("rand",rg(int(rng.integers(5,12)))) for _ in range(150)]+[("bar%d,%d"%(k,L),bar(k,L)) for k in(3,4,5) for L in range(0,5)]
mx=0;mg=9
for nm,A in G:
    n=len(A);p=phi(A);d=A.sum(1);D=np.sqrt(d);S=.5*np.eye(n)+.5*A/np.outer(D,D)
    gap=1-np.linalg.eigvalsh(S)[-2]; assert gap>=p/(2*n)-1e-12; mg=min(mg,gap*n/p)
    r=meet(A)*p/n; mx=max(mx,r)
print("min gap*n/phi",mg,"max meet*phi/n",mx)
# larger: two cliques + low-degree connectors, phi upper bounded by the middle cut
for k,d in((15,2),(15,6),(20,2)):
    n=3*k;A=np.zeros((n,n));A[:k,:k]=A[k:2*k,k:2*k]=1;np.fill_diagonal(A,0)
    for i in range(k):
        for j in range(d): 
            x=2*k+i;y=(i+j)%k+(k if j%2 else 0);A[x,y]=A[y,x]=1
    S=np.zeros(n);S[:k]=1;v=A[:k].sum();p=(v-S@A@S)/v
    print("connector",k,d,"meet",meet(A),"n/phi_cut",n/p,"n/phi^2",n/p**2)
