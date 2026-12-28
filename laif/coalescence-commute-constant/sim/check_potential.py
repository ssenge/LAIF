# Tests Lemma 2 (concavity) and the drift bound of Lemmas 3 and 4 on random reversible chains, for all sets A other than the empty set and V.
import numpy as np
from itertools import product
from scipy.optimize import minimize
f=lambda u:5/6+u/6+np.exp(2*u)/6
rng=np.random.default_rng(3)
s=np.concatenate([np.linspace(1e-4,1,1500,endpoint=False)+3e-4,np.geomspace(1.0001,400,2500)])
ed=np.concatenate([[0],(s[1:]+s[:-1])/2,[s[-1]]]);w=np.diff(ed)
def H(beta,k):
    q=beta.sum()
    if q<=0: return 0.
    g=k@beta; I=s*(beta[:,None]*f(np.minimum(np.outer(g,s),300))).sum(0)
    return (w*((-np.expm1(-I)-s*q*(s<1))/s**2)).sum()+1/s[-1]
rho1=1.6235; worst=9;conc=-9
for trial in range(60):
    n=rng.integers(2,6); c=np.triu(rng.random((n,n))**rng.choice([1,4,10]),1);c=c+c.T; pi=rng.dirichlet(np.full(n,rng.choice([.3,1,5])))
    pi=np.maximum(pi,1e-3);pi/=pi.sum()
    Lp=np.diag(c.sum(1))-c; G=np.linalg.pinv(Lp); d=np.diag(G);R=d[:,None]+d-2*G; T=R.max(); R/=T;c=c*T
    # mu maximizes m R m / 2 (SLSQP, four starts)
    best=None
    for _ in range(4):
        m=rng.dirichlet(np.ones(n))
        r_=minimize(lambda z:-(z@R@z)/2,m,jac=lambda z:-R@z,bounds=[(0,1)]*n,constraints={'type':'eq','fun':lambda z:z.sum()-1},method='SLSQP',options={'ftol':1e-14,'maxiter':500})
        if best is None or r_.fun<best.fun: best=r_
    mu=np.maximum(best.x,0);mu/=mu.sum();r=mu@R@mu/2;Rm=R@mu
    k=2*((Rm[:,None]-r+Rm-r-R)/2+.5-r); assert k.min()>-1e-6 and k.max()<1+1e-6,(k.min(),k.max())
    for bits in product([0,1],repeat=n):
        A=np.array(bits,bool)
        if A.all() or not A.any(): continue
        b=pi*~A; h0=H(b,k); dr=0
        for u in range(n):
            rate=c[u][A!=A[u]].sum()/pi[u]
            b2=b.copy(); b2[u]=pi[u]-b2[u]; dr+=rate*(H(b2,k)-h0)
            t=rng.random();v0=H(np.where(np.arange(n)==u,0,b),k);v1=H(np.where(np.arange(n)==u,pi,b),k);vt=H(np.where(np.arange(n)==u,t*pi,b),k)
            conc=max(conc,(1-t)*v0+t*v1-vt)
        if mu[A].sum()>1e-6: worst=min(worst,-dr/mu[A].sum())
print('min -GH/mu(A)',worst,'must be >=',rho1,'; largest concavity defect',conc)
assert worst>=rho1 and conc<1e-9
print('all checks passed')
