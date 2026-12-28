"""Cross-checks for PROOF.md Sections 2 to 5: spectral bound, permanent identity, lemmas on T/S, n=4,5, and the n=12 failure."""
import numpy as np, sys
from math import comb
from decimal import Decimal as D, getcontext
from jac import jac,conv
from pointwise import pair
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 3)
TS=lambda t:((t/(1+t*t)).sum(),(t*t/(1+t*t)).sum())
def c(n,s): x=rng.normal(size=n)*np.exp(rng.normal(size=n)*s); return x-x.mean()
m={4:0,5:0}; wmin=9; e=-9; L={4:-9,5:-9}; hv=9
for _ in range(20000):
    n=int(rng.integers(4,6)); a=c(n,rng.uniform(0,2)); 
    if rng.random()<.5: a=np.r_[np.ones(n-1),1-n]*np.exp(rng.normal())+.2*c(n,.3); a-=a.mean()
    a*=np.sign(TS(a)[0]); T,S=TS(a); m[n]=max(m[n],T/S)
    if n==5 and T>=2/3*S: y=-a[a<0]; wmin=min(wmin,(((y*y+4*y/3)/(1+y*y))**2).max())
    b=c(n,rng.uniform(0,2)) if rng.random()<.5 else np.r_[np.ones(n-1),1-n]*np.exp(rng.normal())+.05*c(n,.3)
    b-=b.mean(); T2,S2=TS(b); A,Ab=(a,b) if S<=S2 else (b,a)
    t,(T0,S0)=A,TS(Ab); u=(2*t*T0-t*t*S0)/(1+t*t)/n
    L[n]=max(L[n],np.log1p(u).sum()); e=max(e,np.log(pair(a,b))-np.log1p(u).sum()/2)
print("max T/S n=4,5",m,"(proved: 0.7071, 0.75)"); print("min max omega^2",wmin,"(proved 1.25)")
print("max of sum log(1+u)",L); print("max log|E| - half of it (permanent bound, must be <=0)",e)
for _ in range(400):
    n=int(rng.integers(3,7)); al=np.sort(rng.normal(size=n))*2; be=np.sort(rng.normal(size=n))*2
    if min(np.diff(al).min(),np.diff(be).min())<.05: continue
    g,A,B=jac(al,be); u,v=c(n,1),c(n,1); p=rng.uniform(1,2)
    r=np.roots(conv(np.poly(u),np.poly(v),n)); hv=min(hv,(abs(r)**p).sum()/(abs(A@u+B@v)**p).sum())
    f=lambda x:abs(np.polyval(x,1j)); assert abs(f(conv(np.poly(u),np.poly(v),n))/f(np.poly(u))/f(np.poly(v))/pair(u,v)-1)<1e-6
print("min ||Omega||/||Jw||",hv)
getcontext().prec=40
def F(n,p):
    p=D(p); q=D(n).sqrt(); return (n-2)*D(2)**p+(n-2-q)**p+(n-2+q)**p-2*(n-1)-2*D(n-1)**p
print("skew pair n=12: p=1.7",F(12,"1.7"),"p=1.8",F(12,"1.8")); print([ (n,[str(F(n,p))[:7] for p in("1.6","1.7","1.8","1.9","1.95","1.99")]) for n in (10,11,12)])
