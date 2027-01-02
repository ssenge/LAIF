# checks for PROOF.md: Theorem 1 (all networks), Cor. 2 (small p), Theorem 3 (trees)
import numpy as np
from fractions import Fraction as Fr
from brw import best,chk
chk()
rng=np.random.default_rng(3);T=1e-9
def net(W,v,e):
    """network of Theorem 1; asserts every step; returns its stationary prob. of v"""
    s=1-e;q=s**(1/e);d=W.sum(1);tot=d.sum();P=W/d[:,None];pi=d/tot;p=pi[v]
    u=np.linalg.solve(np.eye(len(W))-q*P,np.eye(len(W))[v]);u=np.minimum(u,1)
    assert u.min()>0 and u[v]==1 and (P@u<=u/q*(1+T)).all()
    F=np.maximum(u[:,None],u[None])**e
    assert ((P*F).sum(1)<=u**e/s*(1+T)).all()                 # Lemma
    C=W*F/tot;m=C.sum(1);Q=C/m[:,None]
    assert (Q>=s*P*(1-T)).all() and np.allclose(C,C.T)        # admissible, reversible
    assert np.allclose(m@Q,m)
    assert m.sum()<=(2*p/(1-q))**e*(1+T)
    l=m[v]/m.sum();assert l>=p**s*((1-q)/2)**e*(1-T)
    if W[v,v]==0:
        k=q/(1-q);assert m.sum()<=(2*p+max(0,1-2*p)**s*(2*p*k)**e)*(1+T)
        if (2*p)**s+k**e*max(0,1-2*p)**s<=1: assert l>=2**-e*p**s*(1-T)
    return l,p
worst=9;gap=9;n_=0;pm=1
for it in range(6000):
    n=int(rng.integers(2,25));e=float(rng.uniform(.03,.97));k=it%4
    L=rng.normal(0,[0,1,3,1][k],(n,n));W=np.exp(L)*(rng.random((n,n))<rng.uniform(.05,.9))
    for i in range(1,n):W[i-1 if k==3 else int(rng.integers(i)),i]=np.exp(rng.normal(0,[0,1,3,1][k]))
    W=np.triu(W,int(it%3>0));W=W+W.T
    v=int(rng.integers(n));l,p=net(W,v,e)
    try:b,_=best(W,v,e)
    except np.linalg.LinAlgError:continue
    if p>1e-7:  # float range of the optimiser
        assert l<=b*(1+1e-6);worst=min(worst,b/p**(1-e));gap=min(gap,b/p**(1-e)*2**e);n_+=1;pm=min(pm,p)
print('Theorem 1: 6000 networks ok,',n_,'vs optimum; min lam*/p^(1-e)=%.3f, min times 2^e=%.4f, min p=%.0e'%(worst,gap,pm))
# the extremal one-variable bound  (r^e-1)_+ <= (e/s) q r
r=np.logspace(-6,12,20001)
for e in np.linspace(.005,.995,199):
    s=1-e;assert (np.maximum(r**e-1,0)<=e/s*s**(1/e)*r*(1+T)).all()
E=np.linspace(.0005,.9995,1999);q=(1-E)**(1/E);c=((1-q)/2)**E;k=q/(1-q)
print('constant c(e): min %.4f at e=%.3f; min c(e)*2^e %.4f'%(c.min(),E[c.argmin()],(c*2**E).min()))
X=np.linspace(1e-6,.5,20000)
print('Cor. 2 condition holds for all e at p<= %.4f'%min(X[np.argmax(X**(1-e)+kk**e*(1-X)**(1-e)>1)]/2 for e,kk in zip(E,k)))
# Theorem 3: inequality with loops, and exact recursion on trees (rational arithmetic) against linear algebra
w=np.logspace(-6,8,141)[:,None,None];a=np.logspace(0,10,101)[None,:,None];x=np.r_[0,np.logspace(-6,8,60)][None,None]
for e in np.linspace(.01,.99,50):
    s=1-e;assert ((1+e*w+(1+e)*x+s*w*a**s)/(1+e*w+2*e*x)<=(1+x+w*a)**s*(1+T)).all()
for it in range(400):
    n=int(rng.integers(2,14));par=[0]+[int(rng.integers(i)) for i in range(1,n)]
    c_=[0]+[Fr(int(rng.integers(1,30)),int(rng.integers(1,30))) for _ in range(n-1)]
    lo=[Fr(int(rng.integers(0,9)),3) if it%2 else Fr(0) for _ in range(n)]
    e=Fr(int(rng.integers(1,20)),20);s=1-e;S=[[] for _ in range(n)];A=[0]*n;B=[0]*n
    for i in range(n-1,0,-1):
        A[i]=2+lo[i]/c_[i]+sum(c_[j]*A[j] for j in S[i])/c_[i]
        w_=sum(c_[j] for j in S[i])/c_[i];l_=lo[i]/c_[i]
        B[i]=(2+2*e*w_+(1+e)*l_+s*sum(c_[j]*B[j] for j in S[i])/c_[i])/(1+e*w_+e*l_)
        S[par[i]].append(i);assert A[i]>=2 and float(B[i])<=2*(float(A[i])/2)**float(s)*(1+T)
    D=lo[0]+sum(c_[j] for j in S[0]);R=(lo[0]+sum(c_[j]*A[j] for j in S[0]))/D
    R2=(lo[0]+sum(c_[j]*B[j] for j in S[0]))/D          # from v: uncontrolled step, an upper bound
    W=np.diag([float(t) for t in lo])
    for i in range(1,n):W[i,par[i]]=W[par[i],i]=float(c_[i])
    b,p=best(W,0,float(e));assert abs(float(R)*p-1)<1e-9 and b*float(R2)>=1-1e-9
    assert b>=2**-float(e)*p**float(s)*(1-T)
print('Theorem 3: ok')
# the inequality in tree.py does not match the recursion: path v - y - z has A(y)=4, not 5
W=np.array([[0,1,0],[1,0,1],[0,1,0.]]);assert abs(1/best(W,0,1e-12)[1]-4)<1e-9
