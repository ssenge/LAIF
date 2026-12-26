import numpy as np, itertools as it
from functools import lru_cache
@lru_cache(None)
def tables(n):
    lev=[None]*(n+1); idx={}
    for k in range(1,n+1):
        lev[k]=list(it.combinations(range(n),k))
        for i,s in enumerate(lev[k]): idx[s]=i
    out=[None]*(n+1)
    for k in range(2,n+1):
        same=[];down=[]
        for i,s in enumerate(lev[k]):
            for x in s:
                for y in range(n):
                    if y==x: continue
                    r=tuple(sorted((set(s)-{x})|{y}))
                    (same if len(r)==k else down).append((i,idx[r],x,y))
        out[k]=(len(lev[k]),np.array(same,int).reshape(-1,4),np.array(down,int))
    return lev,out
def levels(C,pi):
    """mean coalescence time from every subset; Q(x,y)=C/pi_x"""
    n=len(pi); Q=C/pi[:,None]; _,T=tables(n); h=np.zeros(n); H=[None,h]
    for k in range(2,n+1):
        N,s,d=T[k]; A=np.zeros((N,N)); b=np.ones(N)
        qs=Q[s[:,2],s[:,3]]; qd=Q[d[:,2],d[:,3]]
        np.add.at(A,(s[:,0],s[:,0]),qs); np.add.at(A,(d[:,0],d[:,0]),qd)
        np.add.at(A,(s[:,0],s[:,1]),-qs); np.add.at(b,d[:,0],qd*h[d[:,1]])
        h=np.linalg.solve(A,b); H.append(h)
    return H
def EC(C,pi): return levels(C,pi)[-1][0]
def Rmat(C):
    n=len(C); L=np.diag(C.sum(1))-C; G=np.linalg.inv(L+np.ones((n,n))/n); d=np.diag(G)
    return d[:,None]+d[None]-2*G
def rho2(R):
    """max over prob mu of mu'R mu/2 (squared radius of the smallest ball), by supports"""
    n=len(R); best=None
    for k in range(2,n+1):
        for S in it.combinations(range(n),k):
            S=list(S); m=np.linalg.solve(R[np.ix_(S,S)],np.ones(k)); lam=1/m.sum(); m=m*lam
            if m.min()>=-1e-12:
                v=lam/2
                if best is None or v>best[0]: mu=np.zeros(n); mu[S]=m; best=(v,mu)
    return best
def mk(th,n):
    C=np.zeros((n,n)); i=np.triu_indices(n,1); C[i]=np.exp(th[:len(i[0])]); C=C+C.T
    p=np.exp(th[len(i[0]):]); return C,p/p.sum()
