"""Batch simulator, yearly ages. phi[w,i,a], K[w,i,j,s] (net kernel, sum over s = C). index 0 = age/lag 1."""
import numpy as np
from scipy.special import wrightomega
def run(r,q,phi,K,steps,burn,rng=None,h0=None):
    W,n,N=phi.shape; K=K.reshape(W,n,n*N); lq=np.log(q)
    lb=np.log(h0) if h0 is not None else np.log(rng.uniform(.05,1,(W,n,N)))   # lb[...,s]=log b(t-1-s)
    acc=np.zeros((W,n)); lo=np.full((W,n),np.inf); hi=np.zeros((W,n)); logsum=np.zeros((W,n)); lphi=np.log(phi, out=np.full(phi.shape,-np.inf), where=phi>0)
    for t in range(steps):
        lam=np.einsum('wik,wk->wi',K,np.exp(lb).reshape(W,n*N))
        e=lphi+lb; m=e.max(2,keepdims=True)
        y=r+lam+m[...,0]+np.log(np.exp(e-m).sum(2))
        b=wrightomega(y+lq)/q; new=y-q*b
        lb=np.concatenate([new[...,None],lb[...,:-1]],2)
        if t==burn-1: lb0=lb[...,0].copy()
        if t>=burn: acc+=b; win=np.exp(lb).sum(2); lo=np.minimum(lo,win); hi=np.maximum(hi,b)
    run.dlog=(lb[...,0]-lb0)/(steps-burn)   # mean yearly change of log b
    return acc/(steps-burn),lo,hi,lb
