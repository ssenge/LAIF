"""Best culls under fixed shares (best-culls-attract.md): random maximizers of Phi and random parity timings (Theorems 1, 2),
arbitrary pulses (Theorem 2), errors (Theorem 4), constant culls with free timings (Theorem 6 (a)), Examples 1 to 3.
Numerical checks, not proofs. Uses holding.py."""
import numpy as np
import holding
from holding import best, EE, hinv
rng=np.random.default_rng(7); holding.rng=rng; A=6
def web(n):
    while True:
        q=rng.uniform(.5,2,n); P=rng.uniform(0,1.5,(n,n))*(rng.random((n,n))<.4); M=rng.uniform(0,2.5,(n,n))*(rng.random((n,n))<.6)
        if max(abs(np.linalg.eigvals(P/q[:,None])))<.9: return rng.uniform(.3,3,n),q,rng.uniform(.5,4.5,n),P,M
def H2(q,P,M): return np.block([[np.diag(q)-P,-M],[-M,np.diag(q)-P]])
def lam(Z): return np.linalg.eigvals(Z).real.min()          # for a Z-matrix: M-matrix iff >= 0
def timing(n,parity=True):
    g=np.zeros((n,n,A+1)); m=g.copy()
    if parity:
        T=2*rng.integers(1,4,n); g[...,2::2]=rng.dirichlet(.4*np.ones(3),(n,n)); m[...,1::2]=rng.dirichlet(.4*np.ones(3),(n,n))
    else:
        T=rng.integers(1,A+1,n); g[...,1:]=rng.dirichlet(.4*np.ones(A),(n,n)); m[...,1:]=rng.dirichlet(.4*np.ones(A),(n,n))
    return T,g,m
def radius(x,q,P,M,T,g,m):                                  # largest modulus of the two-year multipliers
    n=len(q); F=np.eye(A*n)
    for t in (0,1):
        J=np.zeros((A*n,A*n)); J[:-n,n:]=np.eye((A-1)*n)
        for i in range(n):
            if x[t,i]==0: continue
            row=J[(A-1)*n+i]; row[(A-T[i])*n+i]+=1
            for a in range(1,A+1): row[(A-a)*n:(A-a+1)*n]+=(P[i]*g[i,:,a]-M[i]*m[i,:,a])*x[(t-a)%2]
            row/=1+q[i]*x[t,i]
        F=J@F
    return abs(np.linalg.eigvals(F)).max()
def run(x,E,q,r,P,M,T,g,m,b0,N,eps=0.):                     # births from year -A on; errors xi uniform in [-eps,eps]
    n=len(q); b=np.zeros((N+A,n)); b[:A]=b0; xi=rng.uniform(-eps,eps,(N,n)); I=np.arange(n)
    for t in range(N):
        w=b[t:t+A][::-1]; L=np.einsum('ij,ija,aj->i',M,m[...,1:],w)-np.einsum('ij,ija,aj->i',P,g[...,1:],w)
        b[t+A]=hinv(q,E[t%2]*b[t+A-T,I]*np.exp(r-L+xi[t]))
    return b,xi
def ratio(b,xi,x,q,P,M,T,g,m):                              # largest quotient (sum of distances)/(bound of Theorems 2 and 4)
    n=len(q); Y=np.array([x[t%2] for t in range(-A,len(b)-A)]); d=abs(b-Y); U=x.ravel()>0; K=[]; S=[]
    for tau in (0,1):
        for i in range(n):
            if x[tau,i]==0: continue
            k=sum(abs(np.log(b[s+A,i]/x[tau,i])) for s in range(-T[i],0) if s%2==tau)+abs(xi[tau::2,i]).sum()
            k+=sum(P[i]@(g[i,:,a]*d[s+A])+M[i]@(m[i,:,a]*d[s+A]) for s in range(-A,0) for a in range(-s,A+1) if (s+a)%2==tau)
            K.append(k); S.append(d[A:][tau::2,i].sum())
    return (np.array(S)/np.linalg.solve(H2(q,P,M)[np.ix_(U,U)],K)).max()
def start(x): return np.where(x[np.arange(-A,0)%2]>0,x[np.arange(-A,0)%2],1)*np.exp(rng.uniform(-6,2,(A,x.shape[1])))

if __name__=="__main__":
    c=0; top=0; q1=0; q2=0; conv=0; runs=0
    while c<60:                                             # maximizers of Phi
        n=int(rng.integers(1,4)); p,q,r,P,M=web(n); x,V=best(p,q,r,P,M,tries=20)
        if V<1e-6: continue
        U=x.ravel()>0; l=lam(H2(q,P,M)[np.ix_(U,U)])
        if l<0: x,V=best(p,q,r,P,M,tries=400); U=x.ravel()>0; l=lam(H2(q,P,M)[np.ix_(U,U)])     # the first search was too short
        assert l>-1e-6; T=timing(n); R=radius(x,q,P,M,*T); top=max(top,R); assert R<1+1e-6; c+=1
        if l>.05:
            runs+=1; E=np.where(x>0,EE(x,q,r,P,M),0)
            b,xi=run(x,E,q,r,P,M,*T,start(x),1500); q1=max(q1,ratio(b,xi,x,q,P,M,*T)); conv+=abs(b[-2:]-x[np.arange(1498,1500)%2]).max()<1e-6
            b,xi=run(x,E,q,r,P,M,*T,start(x),1500,.1); q2=max(q2,ratio(b,xi,x,q,P,M,*T))
    assert q1<1+1e-6 and q2<1+1e-6
    print("60 maximizers: largest multiplier %.5f; distance/bound without errors %.3f, with errors %.3f; within 1e-6 of the target after 1500 years: %d of %d runs"%(top,q1,q2,conv,runs)); assert conv==runs
    k=[0,0]
    while sum(k)<3000:                                      # arbitrary pulses: unstable iff H_U is not an M-matrix
        n=int(rng.integers(1,4)); p,q,r,P,M=web(n); x=rng.uniform(.05,2,(2,n))*(rng.random((2,n))<.8); U=x.ravel()>0
        if not U.any(): continue
        l=lam(H2(q,P,M)[np.ix_(U,U)])
        if abs(l)<1e-3: continue
        assert (radius(x,q,P,M,*timing(n))>1)==(l<0); k[int(l<0)]+=1
        if lam(np.diag(q)-P-M)>1e-3: assert radius(np.tile(rng.uniform(.05,2,n),(2,1)),q,P,M,*timing(n,False))<1      # constants, any timing
    print("arbitrary pulses: stable %d, unstable %d, as the matrix says"%tuple(k))
    one=lambda a:np.eye(A+1)[a][None,None]; o=np.ones(1); z=np.zeros((1,1))
    q=.5*o; M=z+2.5; r=5*o; x,V=best(o,q,r,z,M); x0=np.full((2,1),1.16555); R=radius(x0,q,z,M,np.array([2]),one(2),one(1))                                # Example 1
    h=1e-3; P0=.5*(x0*(1-EE(x0,q,r,z,M))).sum(); f=lambda u,v:(lambda y:.5*(y*(1-EE(y,q,r,z,M))).sum())(x0+np.array([[u],[v]]))
    assert max(f(h*np.cos(a),h*np.sin(a)) for a in np.linspace(0,6.283,60))<P0
    print("Example 1: local maximum",P0,"two-year multiplier",R,"V",V,x.ravel()); assert abs(R-4.565)<1e-2 and abs(V-2.71905)<1e-4
    p,q,r,P,M=np.array([1.,3]),np.ones(2),np.array([4.,2]),np.array([[0,1.2],[0,0]]),np.array([[0,0],[.6,0]])                                       # Example 2
    x,V=best(p,q,r,P,M); y=np.array([[2.4269,.3596]]*2); Yc=.5*(p*y*(1-EE(y,q,r,P,M))).sum()
    print("Example 2: constant",Yc,"best pulse",x.tolist(),V,"quotient",V/Yc); assert abs(Yc-2.28151)<1e-4 and abs(V-2.57577)<1e-4; H=np.diag(q)-P-M; w=p*EE(y,q,r,P,M)[0]; assert np.linalg.eigvalsh(w[:,None]*H+H.T*w+H.T@np.diag(w*y[0])@H)[0]<-.1
    x=np.ones((2,1)); E=np.full((2,1),1/3); r=np.array([2+np.log(3)]); assert abs(best(o,o,r,z,z+1)[1]-2/3)<1e-6                                                                               # Example 3
    b,_=run(x,E,o,r,z,z+1,np.array([2]),one(2),one(1),start(x),4000); assert abs(b[-1]+b[-2]-2)<1e-6
    b,_=run(x,E,o,r,z,z+1,np.array([6]),one(2),one(3),start(x),12000); w=b[-6:].ravel(); assert abs(w[:3]+w[3:]-2).max()<1e-6
    print("Example 3: last six births",w)
