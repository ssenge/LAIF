"""Two stimuli that share a share rho of their neurons: overlap of the two final sets."""
import numpy as np
def run(n,k,p,mult,T,rho,r):
    be=mult*(2**.5-1)*(2*(1-p)*np.log(n/k)/(p*k))**.5; q=round(rho*k)
    S=(r.random((2*k-q,n),dtype=np.float32)<p).astype(np.float64); W=(r.random((n,n),dtype=np.float32)<p).astype(np.float64); np.fill_diagonal(W,0); out=[]
    for I in (np.arange(k),np.arange(k-q,2*k-q)):
        A=None; first=None
        for t in range(T):
            F=S[I].sum(0)+(0 if A is None else W[A].sum(0)); B=np.lexsort((r.random(n),-F))[:k]
            S[np.ix_(I,B)]*=1+be
            if A is not None: W[np.ix_(A,B)]*=1+be
            A=B
            if first is None: first=B
        out+=[first,A]
    return len(np.intersect1d(out[1],out[2]))/k,len(np.intersect1d(out[1],out[3]))/k
r=np.random.default_rng(1)
for mult in (1.2,3):
    for T in (3,8):
        for rho in (0,.05,.1,.2,.3,.5,.8):
            x=np.array([run(2000,60,.5,mult,T,rho,r) for _ in range(5)])
            print(f'beta={mult}beta* T={T} rho={rho}: overlap first set {x[:,0].mean():.2f}, final set {x[:,1].mean():.2f} (min {x[:,1].min():.2f} max {x[:,1].max():.2f})',flush=True)
