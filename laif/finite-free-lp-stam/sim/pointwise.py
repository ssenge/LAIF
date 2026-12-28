"""Search: max over centred real alpha,beta in R^n of |h(i)|/(|f(i)||g(i)|), h=f[+]_n g (scale s=1).
<=1 for all pairs would imply sum|gamma|^p <= sum|alpha|^p+sum|beta|^p for 0<p<2. Also the direct ratio for a few p."""
import numpy as np, sys, time
from math import comb
def pair(al,be):
    n=len(al); a=al/(1j-al); b=be/(1j-be); ea=np.poly(-a); eb=np.poly(-b)
    return abs(sum((-1)**k*ea[k]*eb[k]/comb(n,k) for k in range(n+1)))
def climb(f,x,rng,it):
    c=f(x); st=1
    for _ in range(it):
        y=x+rng.normal(size=len(x))*st*(rng.random(len(x))<.5)*np.exp(rng.normal()); d=f(y)
        if d>c: x,c=y,d; st=min(3,st*1.3)
        else: st=max(1e-3,st*.95)
    return c,x
if __name__=="__main__":
    rng=np.random.default_rng(0)
    from jac import conv
    ex=lambda n:np.r_[np.ones(n-1),1-n]
    for n in range(3,13):
        def f(x):
            u=x[:n]-x[:n].mean(); v=x[n:]-x[n:].mean()
            if min(abs(u).max(),abs(v).max())<.05: return -1
            return pair(u,v)
        b=max((climb(f,x,rng,400) for x in [rng.normal(size=2*n)*s for s in(.5,1,2,4)]+[np.r_[ex(n),ex(n)]*s for s in (.1,.3,.6,1,2)]),key=lambda z:z[0])
        print(n,"%.6f"%b[0],np.round(b[1][:n]-b[1][:n].mean(),2),np.round(b[1][n:]-b[1][n:].mean(),2),flush=True)
    for n in range(8,16):
        a=lambda p:((n-2)*2**p+abs(n-2-n**.5)**p+(n-2+n**.5)**p)/(2*(n-1)+2*(n-1)**p)
        print("skew pair",n,[round(a(p),4) for p in (1.1,1.3,1.5,1.7,1.9)])
