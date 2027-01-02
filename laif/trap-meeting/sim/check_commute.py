"""Checks for COMMUTE.md, by linear algebra in floating point on random chains."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(523)
def chain(n,const=False):
    s=rng.choice([.5,1.5,3])
    if const:   # circulant
        c=np.exp(rng.normal(0,s,n)); W=np.array([[0. if i==j else c[(i-j)%n]+c[(j-i)%n] for j in range(n)] for i in range(n)]); pi=np.ones(n)/n
    else:
        W=np.triu(np.exp(rng.normal(0,s,(n,n)))*(rng.random((n,n))<rng.choice([.4,1])),1)
        for i in range(1,n): W[rng.integers(i),i]+=np.exp(rng.normal(0,s))
        W=W+W.T; pi=np.exp(rng.normal(0,rng.choice([0,1,2]),n)); pi/=pi.sum()
    L=W/pi[:,None]; L-=np.diag(L.sum(1)); return L,pi
def triple(L,pi,a,b,c):
    """f: harmonic extension of data on contacts; returns solver and index helpers"""
    n=len(pi); I=np.eye(n); K=lambda A,B,C:np.kron(np.kron(A,B),C)
    G=a*K(L,I,I)+b*K(I,L,I)+c*K(I,I,L); x,y,z=np.unravel_index(np.arange(n**3),(n,)*3); off=(x!=y)&(y!=z)&(x!=z)
    def ext(bd,src=0.):
        h=bd.astype(float).copy(); h[off]=np.linalg.solve(-G[np.ix_(off,off)],G[np.ix_(off,~off)]@bd[~off]+src); return h
    return x,y,z,off,ext,pi[x]*pi[y]*pi[z]
def commute(L,pi):
    n=len(pi); k=(np.linalg.inv(np.outer(np.ones(n),pi)-L)-np.outer(np.ones(n),pi))/pi[None]; d=np.diag(k); return k,d,d[:,None]+d[None]-2*k
cnt=0
for it in range(250):
    n=int(rng.integers(3,7)); L,pi=chain(n); k,d,R=commute(L,pi)
    assert np.allclose(k,k.T,atol=1e-6*abs(k).max())
    a,b=rng.random(2)+.01; x,y,z,off,ext,mu=triple(L,pi,a,b,0); xy=(x==y)&(x!=z)
    gp=(R[x,z]+R[y,z]-R[x,y])/2; h=ext(np.where(xy,R[x,z],0.))
    assert np.allclose(h,gp,atol=1e-7*R.max()),'identity (1)'
    f=ext(xy); Rb=pi@R@pi; assert abs(mu@h-Rb/2)<1e-7*R.max(); assert mu@f>=Rb/2/R.max()-1e-9; cnt+=(R.max()<=1.5*Rb)
print('general chains ok; max R <= 1.5 mean R in',cnt,'cases')
def good(pi):   # formula of Theorem 2
    c=pi; Q=np.array([(np.delete(pi,i)**2/(1+pi[i]+2*np.delete(pi,i))).sum() for i in range(len(pi))])
    return (pi**3).sum()+(c*(1+c)*Q/(c+Q)).sum(),Q
for it in range(300):
    n=int(rng.integers(3,8)); pi=np.exp(rng.normal(0,rng.choice([.2,1,3]),n)); pi/=pi.sum(); L=np.outer(np.ones(n),pi)-np.eye(n)
    x,y,z,off,ext,mu=triple(L,pi,1,1,0); f=ext(x==y); p,Q=good(pi); r=np.sqrt((pi**2).sum())
    assert abs(mu@f-p)<1e-9; w=pi[z]*(1+pi[z])/2/(pi[z]+Q[z]); F=1-w*(1/(1+pi[z]+2*pi[x])+1/(1+pi[z]+2*pi[y])); assert np.allclose(F[off],f[off])
    assert p>=max(.5*(1-r)*(1+r*r)+r**4 if r<=.6 else 0,r*r,.36)-1e-9
best=min((minimize(lambda t:good(np.exp(t-t.max())/np.exp(t-t.max()).sum())[0],rng.normal(0,2,n),method='L-BFGS-B').fun,n) for n in (3,5,10,20,40) for _ in range(4))
print('resampling chains ok; smallest P found',best)
for a in (.1,.01):   # three atoms a and N atoms of dust
    N=10**7; q=(1-3*a)/N; Q=2*a*a/(1+3*a)+N*q*q/(1+a+2*q); S=3*(1-a*(1+a)/(a+Q)/(1+3*a)); print('pointwise sum, a =',a,S,12*a/(1+5*a)); assert abs(S-12*a/(1+5*a))<1e-3
# tangent step in the proof of Theorem 2
for r in np.linspace(1e-3,.6,600):
    s,k=r*r,1+2*r; h=lambda c:(1+c)*(s-c*c)/(s+k*c); c0=s/k
    assert (1-c0)*(s-c0**2)>=(s+c0)**3; dh=h(s)*(1/(1+s)-2/(1-s)-k/(2*s*(1+r))); c=np.linspace(0,r,400)
    assert h(s)+dh*(r-s)<=1e-12 and (h(c)>=h(s)+dh*(c-s)-1e-12).all() and abs(h(s)-(1+s)*(1-r)/2)<1e-12 and h(s)+s*s>.366
for n in range(3,40):   # cycle: max R and mean R in closed form, unit conductances
    j=np.arange(n); R=j*(n-j)/n; assert abs(R.mean()-(n*n-1)/(6*n))<1e-9 and abs(R.max()-(n*n-n%2)/(4*n))<1e-9
# the bound mean R / (2 max R) on standard graphs
def info(nm,A):
    n=len(A); L=(A-np.diag(A.sum(1))).astype(float); K=np.linalg.pinv(-L,hermitian=True); d=np.diag(K); R=d[:,None]+d[None]-2*K; print(nm,n,'bound %.3f'%(R.mean()/2/R.max()))
def torus(m,D):
    n=m**D; X=np.array(np.unravel_index(np.arange(n),(m,)*D)).T; A=np.zeros((n,n))
    for k in range(D): Y=X.copy(); Y[:,k]=(Y[:,k]+1)%m; j=np.ravel_multi_index(Y.T,(m,)*D); A[np.arange(n),j]=A[j,np.arange(n)]=1
    return A
for a in((20,1),(9,2),(30,2),(5,3),(11,3),(5,4)): info('torus%s'%(a,),torus(*a))
for k in(3,5,8,10): i=np.arange(2**k); info('cube%d'%k,np.array([[bin(a^b).count('1')==1 for b in i] for a in i]))
print('all ok')
