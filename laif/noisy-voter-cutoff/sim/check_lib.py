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

