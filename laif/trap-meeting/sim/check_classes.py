"""Checks for CLASSES.md. Exact rationals for the constant 23/80, floating point linear algebra for the rest."""
import numpy as np
from fractions import Fraction as Fr
from pmb import prob
# ---- Theorem 2, final step (exact): with b=3/5, delta=1/4, w=4/3 the bound is 23/80 + (S-3/10)^2/4
for s in (Fr(9,25),Fr(1,2),Fr(3,5)):      # both sides are quadratic in s, so three points prove the identity
    b,d=Fr(3,5),Fr(1,4); S=(s-2*d*b+d*d)/(1-d)**2; assert 0<=S<=1
    assert b*(1-S)-b*(b-s)/(1-d)+S*S/4==Fr(23,80)+(S-Fr(3,10))**2/4
# the pointwise inequality (6) on a grid
for e1 in np.linspace(0,1,11):
    for e2 in np.linspace(e1,1,11):
        r=np.linspace(0,4/3,41); assert (e2*r+e1-1<=e1*np.minimum(1,r)+e2*np.maximum(r-1,0)+1e-12).all()
# ---- random chains
rng=np.random.default_rng(0)
def gen(W,pi,sp=(1,1)):
    n=len(pi); L=W/pi[:,None]; L=L-np.diag(L.sum(1)); I=np.eye(n); return L,sp[0]*np.kron(L,I)+sp[1]*np.kron(I,L)
def green(L,pi,c): return np.linalg.inv(c*np.eye(len(pi))-L)/pi[None,:]
def identities(W,pi,c):
    """(1), (2), Lemma 1 and the bound of Theorem 3 at clock c; returns P(M<B)."""
    n=len(pi); L,G2=gen(W,pi); G=green(L,pi,c); a=1/(c*np.diag(G)); p=G/np.diag(G)[None,:]
    x,y=np.divmod(np.arange(n*n),n); mu=pi[x]*pi[y]; D=x==y
    def law(free,c):    # E[e^{-2cN}; W_N=(m,m)] for m, N = exit time of free
        H=np.zeros((n*n,n)); H[np.flatnonzero(D),np.arange(n)]=1
        f=np.flatnonzero(free); d=np.flatnonzero(D); A=2*c*np.eye(len(f))-G2[np.ix_(f,f)]
        if len(f): H[f]=np.linalg.solve(A,G2[np.ix_(f,d)]@H[d])
        return H
    H=law(~D,c); e=mu@H; assert abs((e/a).sum()-1)<1e-7                     # (1)
    abar=pi@a; assert e.sum()>=abar-1e-8                                      # Lemma 1
    low=0
    for z in range(n):
        ok=(x!=z)&(y!=z); d=np.flatnonzero(D); f=np.flatnonzero(ok&~D); Hz=np.zeros((n*n,n)); Hz[d,np.arange(n)]=np.arange(n)!=z
        A=2*c*np.eye(len(f))-G2[np.ix_(f,f)]; Hz[f]=np.linalg.solve(A,G2[np.ix_(f,d)]@Hz[d]); ez=mu@Hz
        assert abs((ez*(1-p[:,z]*p[z])/a).sum()-(1-a[z]))<1e-7               # (2)
    return a,abar,e
for it in range(300):
    n=int(rng.integers(3,7)); W=np.triu(np.exp(rng.normal(0,rng.choice([.3,1,2]),(n,n))),1); W+=W.T
    pi=np.exp(rng.normal(0,rng.choice([0,.5,1.5]),n)); pi/=pi.sum(); P=prob(W,pi)
    rho=1
    for c in 10.0**np.linspace(-3,3,7)*(W.sum(1)/pi).mean():
        a,abar,e=identities(W,pi,c); rho=max(rho,a.max()/a.min())
        for w in (.2,.4,.6): assert P>=e@np.minimum(1,w/a)-w*abar-1e-8        # (4)
    assert P>=1/(1+rho**.5)**2-1e-9   # rho is a lower estimate on a grid, so this is a stronger test
# ---- Theorem 1: birth and death, pointwise, with different speeds
lo=9
for it in range(600):
    n=int(rng.integers(3,9)); W=np.zeros((n,n)); i=np.arange(n-1); W[i,i+1]=W[i+1,i]=np.exp(rng.normal(0,rng.choice([.5,2]),n-1))
    pi=np.exp(rng.normal(0,rng.choice([0,1,2]),n)); pi/=pi.sum(); s=np.r_[0,np.cumsum(1/W[i,i+1])]
    _,G2=gen(W,pi,rng.choice([0.1,1,5],2)); x,y=np.divmod(np.arange(n*n),n)
    for z in range(n):
        fr=(x!=y)&(x!=z)&(y!=z); f=np.flatnonzero(fr); u=((x==y)&(x!=z)).astype(float); u[f]=np.linalg.solve(G2[np.ix_(f,f)],-G2[np.ix_(f,~fr)]@u[~fr])
        out=f[(x[f]<z)==(y[f]<z)]; far=np.where(np.abs(x-z)>np.abs(y-z),x,y)[out]; near=np.where(far==x[out],y[out],x[out])
        if len(out): lo=min(lo,(u[out]-np.abs(s[z]-s[near])/np.abs(s[z]-s[far])).min())
    lo=min(lo,1)
    assert prob(W,pi)>=1/3+2/3*(pi**3).sum()-1e-9
assert lo>-1e-7; print('birth-death: min of f - lower bound',lo)
# ---- Theorem 2 on constant-diagonal chains: circulants, cube
m=9
for it in range(150):
    n=int(rng.integers(3,10)); c=np.exp(rng.normal(0,2,n)); W=np.array([[0. if i==j else c[(i-j)%n]+c[(j-i)%n] for j in range(n)] for i in range(n)])
    P=prob(W,np.ones(n)); m=min(m,P); assert P>=23/80
    if it%5==0:
        c=np.exp(rng.normal(0,4,8)); i=np.arange(8); W=c[i[:,None]^i[None]]; np.fill_diagonal(W,0); P=prob(W,np.ones(8)); m=min(m,P); assert P>=23/80
print('constant diagonal: smallest P seen',m,'\nall asserts pass')
