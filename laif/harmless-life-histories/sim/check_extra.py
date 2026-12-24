"""Theorem B (overcompensation), Theorem E (mortality of classes that exert pressure), random-web scaling."""
import numpy as np
from check_sim_core import run_depletion
from roots import first_k
rng=np.random.default_rng(5)
def rho(X): return max(abs(np.linalg.eigvals(X)))
def jac(e,C,ks,lam,W,st):
    n=len(e); off=np.r_[0,np.cumsum(ks)]; N=off[-1]; J=np.zeros((N,N)); V=np.zeros((n,N))
    for i in range(n):
        V[i,off[i]:off[i+1]]+=W[i]*lam[i]
        for j in range(n): V[i,off[j]+st[i,j]]+=C[i,j]*lam[j]
        V[i]*=e[i]; d=np.arange(off[i],off[i+1]); J[d,d]-=lam[i]; J[d[1:],d[:-1]]+=lam[i]
    J[off[:-1]]+=V; return J
def web(n,ratio):
    e=rng.uniform(.3,.9,n)*rng.choice([-1,1],n); C=rng.normal(size=(n,n)); C*=ratio/rho(abs(C)/(1/abs(e)-1)[:,None]); return e,C
worst=-9
for _ in range(800):
    n=rng.integers(1,5); e,C=web(n,.98); ks=rng.integers(1,25,n)
    J=jac(e,C,ks,ks/rng.uniform(.3,3,n),[rng.dirichlet(np.full(k,.15)) for k in ks],np.array([[rng.integers(0,k) for k in ks] for _ in range(n)]))
    worst=max(worst,np.linalg.eigvals(J).real.max())
print("overcompensation, inside: max Re",worst); assert worst<0
ks_=[]
for _ in range(60):
    n=rng.integers(1,5); e,C=web(n,rng.choice([1.02,1.1,1.25])); T=np.where(e>0,1.,1.5); x0,k=first_k(e,C,T,np.where(C*e[:,None]>0,1.,.5)); assert x0>0 and k; ks_.append(k)
print("overcompensation, outside by 2 to 25%: all 60 unstable; classes per period, quantiles",np.quantile(ks_,[0,.25,.5,.75,1]))
run_depletion(rng)
for n in (100,400,1600):
    A=rng.uniform(-1,1,(n,n))*(rng.random((n,n))<.3); np.fill_diagonal(A,0)
    print("n",n,"harmless limit rho(|A|)/(n C m)",rho(abs(A))/(n*.3*.5),"unstructured limit max Re/(sigma sqrt n)",np.linalg.eigvals(A).real.max()/np.sqrt(n*.3/3))
