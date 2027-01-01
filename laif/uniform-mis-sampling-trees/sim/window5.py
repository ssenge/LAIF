"""Search with many restarts for windows of five vertices, with and without the condition r <= 1."""
import numpy as np, sys
from window import M, kernel, delta
from scipy.optimize import minimize
rng=np.random.default_rng(7)
def dk(theta,k,rmax_free=()):
    theta=np.clip(theta,-25,25); sg=lambda x:1/(1+np.exp(-x))
    t=sg(theta[:k]); u=sg(theta[k:2*k-1]); z=np.exp(theta[2*k-1:2*k+2]); z/=z.sum()
    m=[None]*(k+1); m[k]=z
    for i in range(k-1,0,-1):
        r = t[i]+(1-t[i])*u[i-1] if i not in rmax_free else t[i]+np.exp(theta[k+i-1])  # free: r in [t,inf)
        m[i]=M(r,t[i])@m[i+1]; m[i]/=m[i].sum()
    P=np.eye(3)
    for i in range(k): P=P@kernel(t[i],m[i+1])
    return delta(P)
def search(k,free=(),trials=150):
    best=0;arg=None
    for _ in range(trials):
        res=minimize(lambda x:-dk(x,k,free),rng.normal(0,6,2*k+2),method='Nelder-Mead',options={'maxiter':1500,'xatol':1e-8,'fatol':1e-12})
        if -res.fun>best: best,arg=-res.fun,res.x
    return best,arg
b,a=search(5); print('k=5 regular',b, 3-2*2**.5); sys.stdout.flush()
assert b<=3-2*2**.5+1e-6
for f in [(1,),(2,),(3,),(4,)]:
    b,_=search(5,f,60); print('k=5 free r at',f,round(b,5)); sys.stdout.flush()
b,_=search(5,(1,2,3,4),60); print('k=5 all r free',round(b,5))
