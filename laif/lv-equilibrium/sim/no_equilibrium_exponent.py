"""inf_p E_p(nu,alpha,u,b) of no-equilibrium-rates.md, formula (6), maximized over (alpha,u,b): must be <= 0 for K>=sqrt2/q, value -> 0 only at u=0."""
import numpy as np
from scipy.optimize import minimize
from scipy.special import log_ndtr
def Gf(al,K,g):
    q=1+g; be=K*K*al
    if be>=1/q**2: return -1/(2*K*K*q)
    z=(1+np.sqrt(1-4*g*be))/2; a=z-be/z; t2=be-be**2/z**2
    return al/2*np.log(t2/(a*a+t2))-((1-a)**2/q+t2)/(2*K*K)
def inner(al,u,b,r,p,K,g):
    a=b*u; q=1+g; be=K*K*al
    con=al/2*np.log(be/np.e)+(a*a-(1-a)**2/q)/(2*K*K)-Gf(al,K,g)
    def f(v):
        lt,lam,lz=v; th=np.exp(lt); c=lam*r/np.sqrt(th)
        X=lz-lt/2+c*c/2+log_ndtr(c)-r*r*u*u/2; o=log_ndtr(-r*u); return p@np.logaddexp(X,o)-al*lz+th/(2*K*K)-lam*b/K**2+con
    y=(a+np.sqrt(a*a+4*be))/2
    best=9
    for x0 in ([2*np.log(y),y*u,np.log(y)],[2*np.log(y),0,np.log(y)]):
        s=minimize(f,x0,method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-8,fatol=1e-12)); best=min(best,s.fun)
    return best
laws={'one':([1.],[1.]),'rare huge':([.02,20.],[.9975,.0025]),'half zero':([0.,1.],[.5,.5]),'rare big':([.1,5.],[.96,.04])}
rng=np.random.default_rng(0)
for n,(r,p) in laws.items():
    r=np.array(r);p=np.array(p); r=r/np.sqrt(p@r**2)
    for g in (-.5,.5,.9):
        for f in (1.0001,1.2):
            K=f*np.sqrt(2)/(1+g); worst=(-9,)
            for _ in range(60):
                al=rng.uniform(.2,.9);u=np.exp(rng.uniform(-4,1.2));b=K*rng.uniform(0,1)
                worst=max(worst,(inner(al,u,b,r,p,K,g),al,u,b))
            v=minimize(lambda x:-inner(1/(1+np.exp(-x[0])),np.exp(x[1]),K/(1+np.exp(-x[2])),r,p,K,g) if x[1]>-5 else 1.,[np.log(worst[1]/(1-worst[1])),np.log(worst[2]),np.log(worst[3]/(K-worst[3]))],method='Nelder-Mead',options=dict(maxiter=60))
            print(f'{n:10s} g={g:+.1f} K/lim={f}: random max {worst[0]:+.2e}, local max {-v.fun:+.2e} at u={np.exp(v.x[1]):.3f} alpha={1/(1+np.exp(-v.x[0])):.3f}',flush=True)
