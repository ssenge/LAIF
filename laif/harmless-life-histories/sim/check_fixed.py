"""Theorem C: fertility schedules FIXED (gamma, spread out), only the interaction timings chosen.  Outside -> explicit root with Re z>0."""
import numpy as np
from scipy.optimize import brentq
rng=np.random.default_rng(7)
rho=lambda X:max(abs(np.linalg.eigvals(X)))
mxd=[]
for _ in range(200):
    n=rng.integers(1,6); s=rng.uniform(.2,2,n); C=rng.normal(size=(n,n)); C*=1.05/rho(abs(C)/s[:,None])
    k=rng.integers(1,9,n); T=rng.uniform(.5,2,n); ph=lambda z:(1+z*T/k)**(-1.*k)
    sig=lambda x,w:(np.angle(C)-np.angle(1+s-ph(x+1j*w))[:,None])%(2*np.pi)/w     # c e^{-iw sigma} has the phase of 1+s-phihat
    f=lambda x,w:rho(abs(C)*np.exp(-x*sig(x,w))/abs(1+s-ph(x+1j*w))[:,None])
    w=5.
    while f(0,w)<=1: w*=.8
    # sig jumps by 2 pi/w where a phase wraps, so use a monotone sweep to locate the crossing and a fixed unwrapped branch
    lo=0.; hi=1e-3*w
    while f(hi,w)>1: lo=hi; hi*=1.5
    x=brentq(lambda x:f(x,w)-1,lo,hi,xtol=1e-14); z=x+1j*w; S=sig(x,w)
    r=abs(np.linalg.det(np.diag(1+s-ph(z))-C*np.exp(-z*S))); assert x>0 and r<1e-6,(x,r); mxd.append(S.max()/T.max())
print("200 webs 5% outside, fixed gamma schedules: all have a timing with a root in Re z>0; longest delay / generation time, quantiles",np.quantile(mxd,[0,.5,1]).round(1))
