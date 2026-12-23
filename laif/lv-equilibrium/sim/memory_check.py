"""Memory formula (9) of typical-starts-negative.md at one time: (Gx)_i - N_i - G_ii x_i against gamma*K*int R(T,s) x_i(s) ds.
Smooth cap M=3, Euler scheme, r=1. Then the thresholds K_loc and K_typ, rounded down."""
import numpy as np
rng=np.random.default_rng(1)
def run(S,gam,K,M=3.0,T=4.0,n=400,a0=0.5,nsp=25):
    h=T/n; q=np.sqrt((1+gam)/2); p=np.sqrt((1-gam)/2)
    A,B=rng.standard_normal((2,S,S))/np.sqrt(S)
    G=q*(A+A.T)/np.sqrt(2)+p*(B-B.T)/np.sqrt(2)           # variance 1/S, correlation gamma
    c=lambda s: M-np.logaddexp(0,M-s); dc=lambda s: 1/(1+np.exp(s-M))
    def path(G):
        th=np.full(len(G),np.log(a0)); X=[]
        for _ in range(n+1):
            x=np.exp(th); X.append(x); th=th+h*(1-x+K*c(G@x))
        return np.array(X)
    X=path(G); W=np.diag(X[n]); R=np.zeros(n+1)            # W = D_x(T) U(T,s), backward in s
    for k in range(n,-1,-1):
        d=dc(G@X[k]); R[k]=(np.diag(W)*d).mean()
        if k: x=X[k-1]; d=dc(G@x); W=W+h*(-W*x+K*((W*d)@G)*x)
    L=[];Q=[]
    for i in range(nsp):
        k=np.arange(S)!=i; Xi=path(G[np.ix_(k,k)])
        L.append(G[i]@X[n]-G[i,k]@Xi[n]-G[i,i]*X[n,i]); Q.append(gam*K*h*(R[1:]*X[:-1,i]).sum())
    L=np.array(L);Q=np.array(Q)
    print(f"S={S} gam={gam} K={K} rms(lhs)={np.sqrt((L**2).mean()):.3f} rms(diff)={np.sqrt(((L-Q)**2).mean()):.3f} max|R|={abs(R).max():.3f}",flush=True)
    return np.sqrt(((L-Q)**2).mean()),np.sqrt((L**2).mean())
for gam,K in ((-.5,1.6),(-.9,3.)):
    e1,_=run(100,gam,K); e2,l=run(500,gam,K); assert e2<.35*l

from scipy.stats import norm
from scipy.optimize import brentq
def omega(K,g):                                            # (1+g) K^2 alpha(K) for r=1
    F=lambda u:(1+u*u)*norm.cdf(u)+u*norm.pdf(u)
    u=brentq(lambda u:np.sqrt(F(u))/(F(u)+g*norm.cdf(u))-K,1e-9,60)
    return (1+g)*K*K*norm.cdf(u)
for g in (-.1,-.3,-.5,-.7,-.9):
    k=[brentq(lambda k:omega(k,g)-v,.3,1.39/(1+g)) for v in (.5,1)]
    print("gamma",g,"K_loc, K_typ, sqrt2/(1+gamma) rounded down:",*[np.floor(v*1000)/1000 for v in (*k,np.sqrt(2)/(1+g))])
