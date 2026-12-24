"""Finite-stage ODE versions: spectra on both sides of the criterion. Erlang chains, k_i classes.
v_i = (1+s_i)^{-1}[ sum_m w_im lam x_im + sum_j (P_ij lam x_{j,mp} - M_ij lam x_{j,mm}) ],  x_1' = v - lam x_1, x_m' = lam(x_{m-1}-x_m)."""
import numpy as np
from roots import first_k
rng=np.random.default_rng(1)
def rho(X): return max(abs(np.linalg.eigvals(X)))
def jac(s,P,M,ks,lam,W,mp,mm):
    n=len(s); off=np.r_[0,np.cumsum(ks)]; N=off[-1]; J=np.zeros((N,N)); V=np.zeros((n,N))
    for i in range(n):
        V[i,off[i]:off[i+1]]+=W[i]*lam[i]
        for j in range(n):
            V[i,off[j]+mp[i,j]]+=P[i,j]*lam[j]; V[i,off[j]+mm[i,j]]-=M[i,j]*lam[j]
        V[i]/=1+s[i]
        J[range(off[i],off[i+1]),range(off[i],off[i+1])]-=lam[i]
        r=np.arange(off[i]+1,off[i+1]); J[r,r-1]+=lam[i]
    J[off[:-1]]+=V
    return J
def web(n,ratio):
    """random signed web with rho(S^-1 G)=ratio; the diagonal of G is between-cohort self-limitation"""
    s=rng.uniform(.2,3,n); A=rng.normal(size=(n,n))*(rng.random((n,n))<.7)+1e-3; np.fill_diagonal(A,-abs(A.diagonal())*(rng.random(n)<.5)-1e-3)
    A*=ratio/rho(abs(A)/s[:,None]); return s,np.maximum(A,0),np.maximum(-A,0)
# 1 sufficiency: random stage structures, 2% inside
worst=-9
for _ in range(1500):
    n=rng.integers(1,6); s,P,M=web(n,.98); ks=rng.integers(1,25,n); lam=ks/rng.uniform(.3,3,n)
    W=[rng.dirichlet(np.full(k,.15)) for k in ks]; pick=lambda:np.array([[rng.integers(0,ks[j]) for j in range(n)] for i in range(n)])
    J=jac(s,P,M,ks,lam,W,pick(),pick()); m=np.linalg.eigvals(J).real.max(); worst=max(worst,m)
assert worst<0; print("1500 random stage-structured webs inside: max Re",worst)
# 2 sharpness: outside by 25%, equal generation time, harm from half-grown, benefit from adult class; 80 classes
ks_=[]
for _ in range(60):
    n=rng.integers(2,6); s,P,M=web(n,rng.choice([1.02,1.1,1.25])); D=np.where(P>0,1.,.5)
    x0,k=first_k(1/(1+s),P-M,np.ones(n),D); assert x0>0 and k; ks_.append(k)
print("outside by 2 to 25%: all 60 webs unstable; classes per generation that suffice, quantiles",np.quantile(ks_,[0,.25,.5,.75,1]))
# 3 predator-prey pair, s=q b*: number of classes at which instability starts
for s in (.1,.5,1.):
  for ratio in (1.1,1.5,2,3,5):
    g=ratio*s; out=None
    for k in (2,4,6,8,10,12,16,20,24,32,40,60,80,120,200,300):
        e=np.eye(k)[-1]; J=jac(np.array([s,s]),np.array([[0,0],[g,0]]),np.array([[0,g],[0,0]]),np.array([k,k]),np.array([k,k])*1.,[e,e],np.full((2,2),k-1),np.full((2,2),k//2-1))
        if np.linalg.eigvals(J).real.max()>1e-9: out=k;break
    print("pair s=%.1f, sqrt(g12 g21)/s=%.1f: unstable from k ="%(s,ratio),out)
