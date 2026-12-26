"""General theorem: random groups, susceptible subclasses, infected network, G_k(x)=E exp(-Theta_k.x)
(discrete joint law).  Checks one-step inequality dV <= -sum c(1-p)S* g(s) + sum Q Phi <= 0, Phi<=0, convergence."""
import numpy as np
rng=np.random.default_rng(1)
g=lambda u:u-1-np.log(u)
hh=lambda u:np.where(u<1e-12,1.0,-np.expm1(-u)/np.maximum(u,1e-300))
worst=-1e9; wphi=-1e9; wbound=-1e9; nend=0; maxerr=0; n0=0; worst0=-1e9
for trial in range(700):
    n=rng.integers(1,4); sizes=rng.integers(1,4,n); K=sizes.sum(); grp=np.repeat(np.arange(n),sizes); d_=rng.integers(1,6)
    P=np.zeros((K,K))
    for i in range(n):
        ix=np.where(grp==i)[0]; B=rng.exponential(size=(len(ix),len(ix)))**2*(rng.random((len(ix),len(ix)))<.8)+1e-3
        P[np.ix_(ix,ix)]=B/B.sum(0)*rng.uniform(.05,.99,len(ix))
    p=P.sum(0); Lam=rng.uniform(.01,1,K)
    A=rng.exponential(size=(d_,d_))*(rng.random((d_,d_))<.6); A=A/np.maximum(A.sum(0),1e-9)*rng.uniform(0,.97,d_)
    b=rng.uniform(.05,1,(d_,n))*(rng.random((d_,n))<.6)+1e-3
    q=rng.integers(1,4); pr=rng.dirichlet(np.ones(q))
    Th=rng.exponential(size=(q,K,d_))**3*(rng.random((q,K,d_))<.7)+1e-4; Th*=10**rng.uniform(-2,1.2)
    F=lambda x:pr@(-np.expm1(-Th@x))
    Bk=b[:,grp]*p     # column k: infected states per S_k F_k
    S0=np.linalg.solve(np.eye(K)-P,Lam); Thb=np.einsum('q,qkj->kj',pr,Th)
    M0=A+Bk@(S0[:,None]*Thb); rho=max(abs(np.linalg.eigvals(M0)))
    step=lambda S,x:(Lam+P@(S*(1-F(x))),A@x+Bk@(S*F(x)))
    if rho<=1:   # disease-free: V0
        n0+=1
        w,U=np.linalg.eig(M0.T); l=abs(U[:,np.argmax(w.real)].real); c=(l@b)[grp]
        V0=lambda S,x:(c*S0*g(S/S0)).sum()+l@x
        for _ in range(60):
            S=S0*10**rng.uniform(-2,1.5,K); x=10**rng.uniform(-3,2,d_); S1,x1=step(S,x)
            worst0=max(worst0,(V0(S1,x1)-V0(S,x))/(1+V0(S,x)))
        continue
    S,x=S0*rng.random(K),rng.random(d_)+.01
    for t in range(6000): S,x=step(S,x)
    S1,x1=step(S,x); r=max(abs(S1/S-1).max(),abs(x1/x-1).max())
    if r>1e-10: continue
    Ss,xs=S,x; Fs=F(xs); Es=1-Fs
    if Es.min()<1e-9: continue   # E below rounding: log E not representable here
    nend+=1
    kap=np.einsum('q,qkj,qk->kj',pr,Th,hh(Th@xs)); th=kap*xs/Fs[:,None]; assert abs(th.sum(1)-1).max()<1e-9
    M=A+Bk@(Ss[:,None]*kap); w,U=np.linalg.eig(M.T); assert abs(max(w.real)-1)<1e-7
    d=abs(U[:,np.argmax(w.real)].real); c=(d@b)[grp]; Q=c*p*Ss
    V=lambda S,x:(c*Ss*g(S/Ss)).sum()+(d*xs*g(x/xs)).sum()
    for _ in range(200):
        sc=10**rng.uniform(-3,.7); S=Ss*np.exp(sc*rng.normal(size=K)); x=xs*np.exp(sc*rng.normal(size=d_))
        f=F(x); KL=-Es*(np.log1p(-f)-np.log(Es)) if f.max()<1-1e-9 else None
        if KL is None: continue
        KL=KL-Fs*np.log(f/Fs); Phi=KL-Fs*(th@g(x/xs)); bd=-(c*(1-p)*Ss*g(S/Ss)).sum()+(Q*Phi).sum()
        S1,x1=step(S,x); v=V(S,x); dv=V(S1,x1)-v
        wphi=max(wphi,(Phi/(1+Fs*(th@g(x/xs)))).max()); worst=max(worst,(dv-bd)/(1+v)); wbound=max(wbound,dv/(1+v))
print("endemic models",nend,"max dV",wbound,"max dV-bound",worst,"max Phi",wphi)
print("rho<=1 models",n0,"max dV0",worst0)
assert max(wbound,worst,wphi,worst0)<1e-9
