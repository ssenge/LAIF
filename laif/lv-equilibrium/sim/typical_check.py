"""Checks for typical-starts.md (gamma = 0): the Gaussian identity of Lemma 1, the rate condition K^2 phi(v*) < 1,
and the decay of V from starts independent of G."""
import numpy as np
from scipy.stats import norm
from scipy.optimize import brentq
F=lambda v:(1+v)*norm.cdf(1/np.sqrt(v))+np.sqrt(v)*norm.pdf(1/np.sqrt(v)); phi=lambda v:norm.cdf(1/np.sqrt(v))
rng=np.random.default_rng(7)
# Lemma 1(a)
X,a=rng.exponential(2,(2,10**6));U=rng.normal(0,3,10**6)
assert ((X-a)*(U-X)<=-.5*(X-a)**2+.5*(np.maximum(U,0)**2+a*a-2*U*a)+1e-9).all()
# Lemma 1(b): U = 1+sqrt(v)n, U' given U is Gaussian; quadrature in n split at the kink
h=1e-4
for _ in range(100):
    v,w=rng.exponential(1.5,2)+.05;q=rng.uniform(-1,1)*np.sqrt(v*w);n=np.arange(-1/np.sqrt(v)+h/2,12,h)
    EUp=((1+np.sqrt(v)*n)*(1+q/np.sqrt(v)*n)*norm.pdf(n)).sum()*h   # E U'U_+
    J=F(w)+F(v)-2*EUp;f=F(w)-F(v)+2*phi(v)*(v-q)
    assert abs(J-f)<1e-5*(1+v+w) and f<=phi(v)*(v+w-2*q)+1e-12
print("Lemma 1 ok")
S=1500
for K in (.75,.9,1.1,1.25):
    v=brentq(lambda v:K*K*F(v)-v,1e-6,1e5);G=rng.standard_normal((S,S))/np.sqrt(S);x=np.ones(S)
    for _ in range(20000):
        d=np.maximum(1+K*(G@x),0)-x;x=x+.1*d
        if abs(d).max()<1e-11: break
    else: print(K,"no equilibrium found");continue
    A=x>1e-9;xs=np.where(A,x,0)
    for name,l in (("x(0)=1",np.zeros(S)),("uniform on [0.1,3]",np.log(rng.uniform(.1,3,S)))):
        out=[];dt=.01;mx=-9e9;V0=None
        for k in range(4001):
            y=np.exp(l);b=1+K*(G@y);V=(y-xs-np.where(A,xs*(l-np.log(np.where(A,xs,1))),0)).sum()/S
            if V0 is not None: mx=max(mx,V-V0)
            V0=V
            if k in (0,500,1500,4000): out.append(f"V({k*dt:.0f})/S={V:.4f}")
            l=l+b*dt-np.log1p(y*np.where(abs(b)>1e-9,np.expm1(b*dt)/np.where(b==0,1,b),dt))
        print(f"K={K} K^2phi(v*)={K*K*phi(v):.3f} S={S} {name}: "+" ".join(out)+f"; largest increment of V/S {mx:.1e}",flush=True)
