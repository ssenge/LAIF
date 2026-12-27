"""Numerical sanity test of Lemma 3 (P(e)<=P(e-1)<=0, unpassed bound) and of the tight instance."""
import numpy as np
from fractions import Fraction as F
from cert_layers import Par, run
for R in (2.0001,2.001,2.01,2.1,2.5,3,5,10,50,1000):
    P=Par(R); th,c=P.th,P.c; w1=-9;w2=-9;w3=-9
    for A in list(range(2,400))+[1000,5000,30000]:
        es=int(np.floor(A*P.xf+1e-12)); e=np.arange(es+1); x=e/A
        V=(1+th)*(1+(R+2)*x/(R-2))**(-2/(R+2))-1; be=(R*(1+x))/2-(1-x)
        S=np.cumsum(np.r_[0,(A*V*(1-(1+R)*x))[1:]])
        u=A-1-e; Pi=u*(u+1)/2-(c-1)*A*(A-1)/2+V*(u*(u+1)-R*(A*(A-1)-e*(e+1))/2)
        q=S+Pi; w1=max(w1,q.max()/A**2)
        if es>=1: w2=max(w2,np.diff(q).max()/A)
        w3=max(w3,(S[-1]-(c-1)*A*(A-1)/2)/A**2)
    print(R,'max P/A^2 %.1e'%w1,'max increment/A %.2e'%w2,'max unpassed/A^2 %.2e'%w3)
for R in (F(21,10),F(3),F(6)):
    P=Par(R)
    for n in (20,80,320):
        L=(R-2)*n/2+1; p=[L]+[F(1)]*(n-1); cost,_=run(p,R) if n<=80 else (None,None)
        if cost is None:
            import mrcf; cost=mrcf.run([float(q) for q in p],float(R))
        opt=float(L)+n*(n+1)/2-1; et=(n-1)*float(L-1)
        print(float(R),n,'(cost-c OPT)/eta %.5f'%((float(cost)-P.c*opt)/et),'K* %.5f'%P.K)
