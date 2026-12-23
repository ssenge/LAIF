"""Thresholds of growth-lower-threshold.md, Section 6, in floating point (not certified).
K1: feasibility problem of growth-positive-correlation.md. new: the same with condition (c). Largest feasible K for each rho.
Arguments: values of gamma (default: 0.5 0.8). About ten seconds for each gamma."""
import numpy as np, sys
from scipy.optimize import minimize, brentq
from scipy.stats import norm
n=141
x=np.linspace(-6,6,n); w=norm.pdf(x)*(x[1]-x[0])
Z,E=np.meshgrid(x,x,indexing='ij'); W=np.outer(w,w); ph=norm.pdf(0)
def alpha(K,g,r):   # sqrt(a) r + Kq sqrt(E y^2 1_{y>z}) = 1, a=P(y>z)
    f=lambda z: np.sqrt(norm.sf(z))*r+K*(1+g)*np.sqrt(norm.sf(z)+z*norm.pdf(z))-1
    return norm.sf(brentq(f,0,12)) if f(0)>0 else .5
def minnorm(K,g,s,rho,cs,ce):
    L=np.maximum(K*Z+rho,0)/(1-K*g*cs)
    if (W*L*L).sum()>1: return 9
    c1=s/np.sqrt(2); psi=(c1-rho*ph-K/2)/(K*g)
    if psi<cs*c1: return 9
    E0=(1+K*(1-g)*ce)/(2*K); zp=(s*Z+np.sqrt(1-s*s)*E)/np.sqrt(2)
    A=np.array([np.maximum(Z,0),-zp,Z+rho/(2*K)]); c=np.array([c1,-psi,E0])
    def f(l):
        h=np.tensordot(l,A,1); p=np.maximum(L,h)
        return -((W*(.5*p*p-p*h)).sum()+l@c), (A*(W*p)).sum((1,2))-c
    r=minimize(f,[1,.3,.3],jac=True,method='L-BFGS-B',bounds=[(-50,50),(0,50),(0,50)])
    return -2*r.fun
def ell(K,g):
    a0=alpha(K,g,0.); rs=np.concatenate([np.linspace(.01,1,40),np.linspace(1.1,17,60)])
    return a0,max((a0-alpha(K,g,r))/r for r in rs)
def feasible(K,g,rho,new):
    c=0.
    if new: a0,be=ell(K,g); c=K*K*(1-g)*(a0-be*rho)
    ce=c/(K*(1-g)); lo=(K/2+rho*ph)*np.sqrt(2)
    if lo>=1: return False
    v=[(minnorm(K,g,s,rho,0.,ce),s) for s in np.linspace(lo+1e-6,1-1e-6,9)]
    if min(v)[0]<=1: return True
    s0=min(v)[1]; d=(1-lo)/8
    return any(minnorm(K,g,s,rho,0.,ce)<=1 for s in np.linspace(max(lo+1e-6,s0-d),min(1-1e-6,s0+d),9))
def top(g,rho,new):
    a,b=np.sqrt(2)/(1+g)*1.0005,1.4
    if not feasible(a,g,rho,new): return 0.
    # downward scan, then bisection
    for K in np.arange(1.2,a,-.02):
        if feasible(K,g,rho,new): a=K;b=K+.02;break
    else: b=a+.02
    for _ in range(4):
        m=(a+b)/2
        if feasible(m,g,rho,new): a=m
        else: b=m
    return b
for g in map(float,sys.argv[1:] or (.5,.8)):
    print(g,'Kc %.4f'%(np.sqrt(2)/(1+g)),'K1 %.4f'%top(g,0.,0),'new(rho=0,.05,.15,.4)',*['%.4f'%top(g,r,1) for r in(0.,.05,.15,.4)],flush=True)
