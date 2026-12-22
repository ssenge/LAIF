"""Fast life cycles, rho = 0: pi(xi) = share of time in each stage, G(0) -> 1 pi^T/q. Bulk threshold K = q/sqrt(L E|pi|^2), rank-one threshold K = q/(sqrt(L) E[pi.Z]), xi = K sqrt(L) Z.
Ratio h at the bulk threshold: E[pi.Z]/sqrt(E|pi|^2). pi = projection of lam*Z on the simplex (optimal family); lam = inf: all time in the best stage."""
import numpy as np
rng=np.random.default_rng(0); n=400000
def proj(Y):
    U=-np.sort(-Y,1); c=np.cumsum(U,1)-1; j=np.arange(1,Y.shape[1]+1); k=(U-c/j>0).sum(1); return np.maximum(Y-(c[np.arange(len(Y)),k-1]/k)[:,None],0)
for L in (2,3,4,5,8):
    Z=rng.normal(size=(n,L)); o=[]
    for lam in (.1,.2,.3,.4,.5,.7,1,1.5,3,1e4):
        p=proj(lam*Z); o.append(((p*Z).sum(1).mean()/np.sqrt((p*p).sum(1).mean()),lam))
    s=[]
    for t in (.5,1,2,4):
        e=np.exp(t*Z); e/=e.sum(1,keepdims=True); s.append((e*Z).sum(1).mean()/np.sqrt((e*e).sum(1).mean()))
    print(L,'best ratio %.3f at lam %s | best stage only %.3f | softmax t=.5,1,2,4:'%(*max(o),o[-1][0]),np.round(s,3))
