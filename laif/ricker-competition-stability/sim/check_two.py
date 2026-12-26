# Theorem 1: 2-cycles (p+-xi,q+-eta) exist iff not[p,q<2 and (2-p)(2-q)>=c p q]; amplitude law near the flip.
import numpy as np
from scipy.optimize import brentq
f=lambda t,p: 2*np.arctanh(t/p)-t
def inv(h,p):                        # largest root xi of f(xi)=h, h>0
    lo=0 if p<=2 else brentq(lambda t:f(t,p),1e-9*p,p*(1-1e-15)); return brentq(lambda t:f(t,p)-h,lo,p*(1-1e-15))
rng=np.random.default_rng(1); cnt=[0,0]
for _ in range(1500):
    p,q=rng.uniform(.1,3,2); a=np.exp(rng.normal()); c=rng.uniform(.01,.99); b=c/a
    H=[inv(a*e,p)-f(e,q)/b if a*e<f(p*(1-1e-15),p) else p-f(e,q)/b for e in np.r_[q*np.geomspace(1e-9,.5,200),q*(1-np.geomspace(.5,1e-14,200))]]
    ex=max(H)>0 ; stable=p<2 and q<2 and (2-p)*(2-q)>=c*p*q     # H<0 as eta->q, so H>0 somewhere gives a root
    J=c*p*q/((2-p)*(2-q)) if p<2 and q<2 else 9
    if abs(J-1)<.02: continue
    assert ex==(not stable),(p,q,a,c,J); cnt[int(ex)]+=1
print('2-cycle exists / does not exist',cnt[1],cnt[0])
for p,q,a in [(1.2,.9,1.3),(.5,1.8,2.),(1.9,.3,.7)]:
    A,B=2/p-1,2/q-1; d=1e-5; c=A*B+d; b=c/a; K=2/3*(B/p**3+A**3/(a*a*q**3)); xi0=np.sqrt(d/K)
    xi=brentq(lambda t:f(f(t,p)/a,q)-b*t,.5*xi0,2*xi0); print('amplitude ratio computed/law %.5f'%(xi/xi0))
