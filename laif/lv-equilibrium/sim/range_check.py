"""Condition (S) of typical-starts-range.md for equal rates, on a grid in (sigma, c), floating point.

The inner problem over (lambda, mu) is convex. A negative maximum means that (S) holds on the grid.
"""
import sys

import numpy as np
from scipy.optimize import brentq, minimize
from scipy.special import ndtr
phi=lambda a: np.exp(-a*a/2)/np.sqrt(2*np.pi)
f2=lambda a:(1+a*a)*ndtr(a)+a*phi(a)
f1=lambda a:a*ndtr(a)+phi(a)
gl,gw=np.polynomial.legendre.leggauss(60)
def star(gam,K):
    k=lambda u: np.sqrt(f2(u))/(f2(u)+gam*ndtr(u))-K
    u=brentq(k,1e-12,1e3); return u,1/u**2,K*np.sqrt(f2(u))
def setup(gam,K):
    u,v,z=star(gam,K); sv=np.sqrt(v)
    g=[];w8=[]
    for a,b in [(-9,-u-3),(-u-3,-u-.3),(-u-.3,-u),(-u,-u+.3),(-u+.3,-u+3),(-u+3,9)]:
        if b<=a: continue
        g.append((a+b)/2+(b-a)/2*gl); w8.append((b-a)/2*gw)
    g=np.concatenate(g); w8=np.concatenate(w8)*phi(g)
    Y=1+sv*g; x=np.maximum(Y,0)/z; w=np.maximum(-Y,0)
    mx=np.sqrt((w8*x*x).sum()); assert abs(mx-sv/K)<1e-8 and abs(w8.sum()-1)<1e-9
    return g,w8,x,w,mx
def D(th,S,q,K,sig,c):   # th=(log lam, mu); value and gradient
    g,w8,x,w,mx=S; lam=np.exp(th[0]); mu=th[1]
    s=q*K*sig*np.sqrt(max(1-c*c,1e-14)); m=q*K*sig*c*g-w+mu*x
    b=(m+lam*x)/s                       # p=(x+t/lam)_+ = s(b+n)_+/lam
    Ep=s*f1(b)/lam; Ep2=s*s*f2(b)/lam**2
    # E t^2-(t+lam x)_-^2 : (t+lx)^2-(.)_-^2=(.)_+^2
    Psi=(s*s*f2(b)-2*m*lam*x-(lam*x)**2)/(2*lam)
    Ed2=Ep2-2*x*Ep+x*x; Edx=(Ep-x)*x
    val=-1+lam/2-mu*c*mx/sig+(w8*Psi).sum()/sig**2
    return val,np.array([lam*(.5-.5*(w8*Ed2).sum()/sig**2),(w8*Edx).sum()/sig**2-c*mx/sig])
def inf(S,q,K,sig,c,starts=None):
    best=(9,None,None)
    for t0 in ([(-.3,0.)] if starts is None else starts):
        r=minimize(D,t0,args=(S,q,K,sig,c),jac=True,method='BFGS',options=dict(gtol=1e-8,maxiter=300))
        if r.fun<best[0]: best=(r.fun,r.x,np.abs(r.jac).max())
    return best
def scan(gam,K,ns=70,nc=41):
    q=1+gam;S=setup(gam,K);mx=S[4];top=(-9,)
    sg=np.concatenate([np.geomspace(1e-3,1e3,ns)*mx, np.linspace(.2,4,ns)*mx])
    for sig in sg:
        lo=max(-1,-mx/sig)
        for c in np.unique(np.r_[np.linspace(lo,1,nc),lo+1e-3,1-1e-3]):
            f,t,gr=inf(S,q,K,sig,c)
            if f>-0.002: f,t,gr=inf(S,q,K,sig,c,[(-.3,0),(.3,1),(-1,-1),(0,-3)])
            if f>top[0]: top=(f,sig/mx,c,np.exp(t[0]),t[1],gr)
    # refine max
    r=minimize(lambda a:-inf(S,q,K,abs(a[0])*mx,np.clip(a[1],max(-1,-1/abs(a[0])),1))[0],top[1:3],method='Nelder-Mead',options=dict(xatol=1e-4,fatol=1e-9,maxiter=150))
    return top,-r.fun,r.x
if __name__=="__main__":
    # Monte Carlo check of D
    gam, K, c, lam, mu = .3, 1., -.4, .8, .5; S = setup(gam, K); u, v, z = star(gam, K); sig = .7 * S[4]
    g, g2 = np.random.default_rng(1).standard_normal((2, 4000000)); Y = 1 + np.sqrt(v) * g; x = np.maximum(Y, 0) / z
    t = (1 + gam) * K * sig * (c * g + np.sqrt(1 - c * c) * g2) - np.maximum(-Y, 0) + mu * x; d = np.maximum(t / lam, -x)
    mc = -1 + lam / 2 - mu * c * S[4] / sig + (d * t - lam / 2 * d * d) / sig ** 2
    assert abs(D((np.log(lam), mu), S, 1 + gam, K, sig, c)[0] - mc.mean()) < 4 * mc.std() / 2000
    np.seterr(all='ignore')  # extreme trial steps of the optimizer
    T = {.05: 1.342, .1: 1.273, .2: 1.146, .3: 1.035, .4: .940, .5: .858, .6: .787, .7: .726, .8: .673, .9: .626}
    for gam in map(float, sys.argv[1:]) if sys.argv[1:] else T:
        edge = 2 ** .5 / (1 + gam); out = []
        for fac in (.95, 1., 1.02):
            K = min(T[gam] * fac, (T[gam] + edge) / 2)
            r = scan(gam, K, 30, 17)[1]; out.append((round(K, 4), round(float(r), 5)))
        print(f'gamma={gam} limit {edge:.4f}: (K, max over the grid of min D)', out, flush=True)
        assert out[0][1] < 0 and out[1][1] < 0 < out[2][1]
