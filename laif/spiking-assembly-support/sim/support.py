"""Projection of a stimulus with plasticity: size of the union of the first T caps in units of k."""
import numpy as np
def run(n,k,p,c,T,seed):
    r=np.random.default_rng(seed); L=np.log(n/k); beta=c*(2**.5-1)*np.sqrt(2*(1-p)*L/(p*k))
    S=(r.random((k,n),dtype=np.float32)<p).astype(np.float32); W={}; A=None; seen=np.zeros(n,bool); out=[]
    for t in range(T):
        F=S.sum(0)
        if A is not None:
            for a in A:
                if a not in W: W[a]=(r.random(n,dtype=np.float32)<p).astype(np.float32)
                F=F+W[a]
        B=np.argpartition(-(F+r.random(n)*1e-3),k)[:k]
        S[:,B]*=1+beta
        if A is not None:
            for a in A: W[a][B]*=1+beta
        A=B; seen[B]=True; out.append(round(seen.sum()/k,2))
    return beta,out
for n,k,p in ((20000,100,.2),(200000,100,.2)):
    for c in (0,.5,.8,1,1.2,1.5,2,3):
        b,o=run(n,k,p,c,20,1); print(n,k,p,'beta/beta*',c,'beta %.3f'%b,o[0],o[1],o[2],o[4],o[9],o[19],flush=True)
