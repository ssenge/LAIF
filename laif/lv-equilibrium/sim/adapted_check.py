"""Checks for typical-starts-full.md.
1. Thresholds K_loc, K_new (r = 1), rounded down.
2. The identity y.Gy = (1+gamma) y.zeta along the dynamics with input frozen on steps of length 0.1, S = 500 and 2000."""
from math import erf, exp, sqrt, pi, floor
from scipy.optimize import brentq
import numpy as np
Ph = lambda s: .5*(1+erf(s/sqrt(2))); ph = lambda s: exp(-s*s/2)/sqrt(2*pi)
def st(g, u):
    P = Ph(u); F = (1+u*u)*P+u*ph(u); K = sqrt(F)/(F+g*P); z = K*sqrt(F)
    return K, P, z, (1-z)/(2*(1+z)) if z < 1 else 0
def H(g, u): K, P, z, d = st(g, u); return (1+g)**2*K*K*(P+d)
def L(g, u): K, P, z, d = st(g, u); return 2*(1+g)*K*K*P
dn = lambda v: floor(v*1000)/1000
for g in [.05, .1, .2, .3, .4, .5, .6, .7, .8, .9]:
    print("gamma", g, "K_loc, K_new, sqrt2/(1+gamma):", dn(st(g, brentq(lambda u: L(g, u)-1, 1e-6, 20))[0]),
          dn(st(g, brentq(lambda u: H(g, u)-1, 1e-6, 20))[0]), dn(sqrt(2)/(1+g)))
rng=np.random.default_rng(2)
def run(S,g,K,th=.1,n=25):
    p=(np.sqrt(1+g)+np.sqrt(1-g))/2; p2=(np.sqrt(1+g)-np.sqrt(1-g))/2; q=1+g
    Gm=rng.standard_normal((S,S))/np.sqrt(S); G=p*Gm+p2*Gm.T
    # equilibrium by damped iteration of the dynamics (frozen steps), then support polish
    def step(x,h): u=1+K*(G@x); e=np.exp(np.clip(u*h,-50,50)); return np.maximum(x*e/(1+x*np.where(abs(u)<1e-9,h,(e-1)/np.where(u==0,1,u))),1e-300)
    x=np.ones(S)
    for _ in range(1500): x=step(x,.03)
    A=x>1e-3
    for _ in range(60):
        xs=np.zeros(S); xs[A]=np.linalg.solve(np.eye(A.sum())-K*G[np.ix_(A,A)],np.ones(A.sum())); u=1+K*G@xs; B=np.where(A,xs>0,u>0)
        if (B==A).all(): break
        A=B
    E=xs/np.linalg.norm(xs); gs=G@E; m0=E@gs/q; Q=[E]; Th=[gs-g*m0*E]; er=[]
    x=rng.uniform(.2,2,S)
    for m in range(n):
        y=x-xs; v=y.copy()
        for _ in range(2):
            for qq in Q: v-=(qq@v)*qq
        v/=np.linalg.norm(v); Gv=G@v; Th.append(Gv-g*sum((t@v)*qq for t,qq in zip(Th,Q))); Q.append(v)
        c=np.array([a@y for a in Q]); ze=sum(a*t for a,t in zip(c,Th)); er.append(abs(y@(G@y)-q*(y@ze))/(y@y)); x=step(x,th)
    T=np.array(Th[1:]); Gr=T@T.T
    print(f"S={S} g={g} K={K} eq_ok={(B==A).all()} ident_err={max(er):.4f} |Gram-I|max={abs(Gr-np.eye(len(Gr))).max():.4f} op={np.linalg.norm(Gr-np.eye(len(Gr)),2):.3f} max|theta0.theta_j|={abs(T@Th[0]).max():.4f} |th0|^2={Th[0]@Th[0]:.3f}",flush=True)
for S in (500, 2000):
    run(S, -.7, 3.5); run(S, -.3, 1.8); run(S, .6, .75)
