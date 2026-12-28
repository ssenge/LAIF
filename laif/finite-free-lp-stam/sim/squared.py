"""The squared version ||s(h)||_p^-2 >= ||s(f)||_p^-2 + ||s(g)||_p^-2 fails for n=4: find small integer roots, then 50-digit check."""
import numpy as np, itertools, mpmath as mp
from jac import conv,score
def rat(a,b,p,e=2):
    g=np.sort(np.roots(conv(np.poly(a),np.poly(b),4)).real); N=lambda x:(abs(score(x))**p).sum()**(-e/p); return N(g)/(N(a)+N(b))
best={}
gaps=[1,2,3,5,10,20,50,100]
for A in itertools.product(gaps,repeat=3):
    if A[0]!=1: continue
    a=np.cumsum((0,)+A).astype(float)
    for B in itertools.product(gaps,repeat=3):
        b=np.cumsum((0,)+B).astype(float)
        for p in (1.1,1.5):
            r=rat(a,b,p)
            if r<best.get(p,(9,))[0]: best[p]=(r,a,b)
mp.mp.dps=50
def hp(a,b,p):
    from math import factorial as F
    def poly(r):
        c=[mp.mpf(1)]
        for x in r: c=[(c[i] if i<len(c) else 0)-(x*c[i-1] if i else 0) for i in range(len(c)+1)]
        return c
    x,y=poly(map(int,a)),poly(map(int,b)); h=[sum(mp.mpf(F(4-i)*F(4-k+i))/(24*F(4-k))*x[i]*y[k-i] for i in range(k+1)) for k in range(5)]
    g=[mp.re(z) for z in mp.polyroots(h,maxsteps=500,extraprec=400)]
    N=lambda r,e:mp.fsum(abs(mp.fsum(1/(mp.mpf(u)-v) for j,v in enumerate(r) if j!=i))**p for i,u in enumerate(r))**(-e/p)
    a,b=[int(t) for t in a],[int(t) for t in b]
    return [mp.nstr(N(g,e)/(N(a,e)+N(b,e)),20) for e in (mp.mpf(2),p/(p-1))]
for p in best: print(p,best[p],hp(best[p][1],best[p][2],mp.mpf(p)))
