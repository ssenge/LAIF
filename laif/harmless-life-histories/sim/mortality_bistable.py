# explicit predator-prey web: criterion of Theorem 1 holds, equilibrium locally stable, yet a stable alternating state exists
import numpy as np
from mortality_doubled import f,fix
def cyc(P,x0=0.):
    x=x0
    for _ in range(20000): x=f(f(x,P),P)
    return x,f(x,P)
def slope(P):
    E=fix(P);h=1e-5;return -(f(E+h,P)-f(E-h,P))/2/h
def search(positive):
    best=None
    for r1 in (2,4,6):
      for c2 in np.linspace(.8,8,25):
        for c1 in np.linspace(.3,.98,24):
          for E in np.linspace(.3,r1-.05,24):        # choose the equilibrium, solve for r2
            e=np.exp(-E);s=c1+c2*e*(1+r1-E)
            if not .6<s<.997 or (best and s>=best[0]): continue
            P=(np.array([0.,1.]),[c1,c2],1.,r1,E-(r1-E)*(c1+c2*e),1.);x=0.
            for _ in range(200): x=f(f(x,P),P)
            if E-x>.05 and f(x,P)<(r1-.02 if positive else 1e9): best=(s,P,E,cyc(P))
    return best
# full age-structured simulation, parity life history. prey: eaten at 2 (weight c1), killed at 3 (loss 1), eaten at 4 (c2), breeds 6. predators: act at 2, breed at 4. q=1
def sim(P,b0,T=4000):
    (_,_),(c1,c2),_,r1,r2,_=P
    from collections import deque
    A=8;b1=[b0[t%2][0] for t in range(A)];b2=[b0[t%2][1] for t in range(A)];E=[b0[t%2][1] for t in range(A)]
    from math import exp,log
    def rec(B):                                   # b e^b=B
        x=log(1+B)
        for _ in range(50): x=x-(x*exp(x)-B)/(exp(x)*(1+x))
        return x
    for t in range(A,T):
        E.append(b2[t-2]); F=c1*b1[t-2]+c2*b1[t-4]*exp(-E[t-1])
        x=rec(b1[t-6]*exp(r1-E[t-3]));y=rec(b2[t-4]*exp(r2+F));b1.append(x);b2.append(y)
    return np.array([b1[-2:],b2[-2:]])
for positive in (False,):
    best=search(positive);print('positive' if positive else 'any',best)
    if not best: continue
    s,P,E,(lo,hi)=best;print("eq b=(%.4f,%.4f)"%(P[3]-E,E))
    a=sim(P,[(P[3]-E+.02,E-.02),(P[3]-E-.02,E+.02)]);b=sim(P,[(P[3]-lo,hi),(max(P[3]-hi,0)+.002,lo+.001)])
    print("near start",a,"\nfar start",b)
    assert np.ptp(a[1])<1e-3 and np.ptp(b[1])>.05
    assert np.allclose(sorted(b[1]),[lo,hi],atol=1e-3)
    e=np.exp(-E);c1,c2=P[1];b1=P[3]-E
    # Theorem 1 in the form g12 g21 (1+p s1) <= q1 q2
    X=c1+c2*e;p=c2*e/X;print("X(1+p s1)=",X*(1+p*b1))
