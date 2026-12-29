"""Checks for PROOF.md (numpy, scipy, sympy, mpmath). Part 1 and part 7 are used in the proofs (exact / interval arithmetic); the rest is a floating cross-check."""
import numpy as np
from functools import reduce
from scipy.optimize import minimize_scalar
from scipy.special import gammaln
import sympy as sp
from math import comb
L=sp.symbols('L',positive=True); Q=sp.Rational
lo,hi=Q(6931471805,10**10),Q(6931471806,10**10)   # ln 2
def setp(n,k):
    global s,sp_,e,de,t
    n=Q(n); l=2*n+1; s=n/l; sp_=1/l**2; e=Q(1,2**k); t=k*L/l; de=-2*t*e
def T(x,a): # prob(out=x) and derivative, input excited with probability a
    p=s*(1-e)+e*a; d=sp_*(1-e)-s*de+de*a
    return (p,d) if x else (1-p,-d)
def weight(N,k,mix): # value, derivative of prob of one string of weight k
    P=D=0
    for w,a in mix:
        (p1,d1),(p0,d0)=T(1,a),T(0,a)
        P+=w*p1**k*p0**(N-k); D+=w*((k*p1**(k-1)*d1*p0**(N-k) if k else 0)+((N-k)*p0**(N-k-1)*d0*p1**k if k<N else 0))
    return P,sp.expand(D)
def report(name,F,G):
    d=sp.Poly(sp.expand(F-G),L); c=d.all_coeffs(); print(name,"F-Fprod =",d.as_expr())
    # monotone bound: positive coefficients at hi, negative at lo
    ub=sum(c_*(hi if c_>0 else lo)**(len(c)-1-i) for i,c_ in enumerate(c))
    print("   upper bound",float(ub),"R=",float((F/G).subs(L,sp.log(2)))); assert ub<0
h=Q(1,2)
def prod_exact(N,p): m=(1-p)*T(1,0)[0]+p*T(1,1)[0]; dm=(1-p)*T(1,0)[1]+p*T(1,1)[1]; return N*dm**2/(m*(1-m))
def ghz_exact(N,w,p1=h,g=1): # g*(GHZ-type diagonal)+(1-g)*product, coherence between 0..0 and 1..1 = w*sqrt(p0 p1)
    mix=[(g*(1-p1),0),(g*p1,1),(1-g,p1)]; W=[weight(N,k,mix) for k in range(N+1)]
    F=sum(comb(N,k)*W[k][1]**2/W[k][0] for k in range(1,N))
    (a,da),(b,db)=W[0],W[N]; c2=w**2*p1*(1-p1)*e**N; r=-N*t  # c'/c = N/2 * eta'/eta
    # adj(rho) rho' with rho=[[a,c],[c,b]], c'=r c
    A=b*da-c2*r; B=b*r-db; C=a*r-da; E=a*db-c2*r   # off-diagonals carry a factor c each
    return sp.expand(F+(da**2+db**2+2*c2*r**2+(A**2+E**2+2*c2*B*C)/(a*b-c2))/(a+b))

print("1. exact examples (L = ln 2)")
P=Q(1,50)
setp(1,1); report("A classical N=2, p1=1/50, n=1, eta=1/2",ghz_exact(2,0,P),prod_exact(2,P))
report("B entangled N=2, same, coherence sqrt(p0p1)/10",ghz_exact(2,Q(1,10),P),prod_exact(2,P))
setp(Q(1,10),4); report("C pure GHZ N=3, n=1/10, eta=1/16",ghz_exact(3,1),prod_exact(3,h))
report("D pure GHZ N=5, n=1/10, eta=1/16",ghz_exact(5,1),prod_exact(5,h))
setp(Q(3,2),2); P=Q(1,25); report("E th-m N=5, eta_mix=3/4, p1=1/25, n=3/2, eta=1/4",ghz_exact(5,Q(3,4),P,Q(3,4)),prod_exact(5,P))
B=sp.symbols('B'); f=30*B**2*(1-B)**2; S=sp.cancel(sp.diff(f,B)/f); I=lambda g:sp.integrate(sp.cancel(g*f),(B,0,1))
print("E[S^2],E[S(1+BS)],E[(1+BS)^2],E[(1+(B-1/2)S)^2]:",I(S**2),I(S*(1+B*S)),I((1+B*S)**2),I((1+(B-h)*S)**2))
assert (I(S**2),I(S*(1+B*S)),I((1+B*S)**2),I((1+(B-h)*S)**2))==(40,20,15,5)

# floating point: full density matrices, bit 1 = excited
def sup(n,t):  # d/dn of superop pieces
    l=2*n+1; e=np.exp(-l*t); s=n/l; ds=1/l**2; de=-2*t*e
    return s,e,ds,de
def chan(rho,N,n,t):
    s,e,ds,de=sup(n,t)
    # T: vec of qubit (00,01,10,11) -> out ; index1 = excited
    def M(s,e): 
        r=np.sqrt(e); a=s*(1-e); b=(1-s)*(1-e)
        return np.array([[1-a,0,0,b],[0,r,0,0],[0,0,r,0],[a,0,0,1-b]])
    m=M(s,e)
    da=ds*(1-e)-s*de; db=-ds*(1-e)-(1-s)*de; dr=de/2/np.sqrt(e)
    dm=np.array([[-da,0,0,db],[0,dr,0,0],[0,0,dr,0],[da,0,0,-db]])
    X=rho.reshape([2]*(2*N)); perm=[k for i in range(N) for k in(i,N+i)]
    X=X.transpose(perm).reshape([4]*N)
    def ap(X,A,i): return np.moveaxis(np.tensordot(A,X,(1,i)),0,i)
    # carry derivative
    D=np.zeros_like(X)
    for i in range(N): D=ap(D,m,i)+ap(X,dm,i); X=ap(X,m,i)
    inv=np.argsort(perm); d=2**N
    f=lambda Y:Y.reshape([2]*(2*N)).transpose(inv).reshape(d,d)
    return f(X),f(D)
def qfi(r,d):
    w,v=np.linalg.eigh(r); A=np.abs(v.conj().T@d@v)**2; S=w[:,None]+w[None,:]
    return float(np.sum(np.where(S>1e-15,2*A/np.maximum(S,1e-300),0)))
def red(rho,N,i):
    X=rho.reshape(2**i,2,2**(N-1-i),2**i,2,2**(N-1-i)); return np.einsum('aibajb->ij',X)
def R(rho,N,n,t):
    F=qfi(*chan(rho,N,n,t)); G=sum(qfi(*chan(red(rho,N,i),1,n,t)) for i in range(N)); return F/G
def ghz(N,p=.5):
    v=np.zeros(2**N,complex); v[0]=p**.5; v[-1]=(1-p)**.5; return np.outer(v,v.conj())
def prod(p,N): return reduce(np.kron,[np.diag([p,1-p]).astype(complex)]*N)
def state(N,p1,w,g):
    r=(1-g)*prod(1-p1,N); r[0,0]+=g*(1-p1); r[-1,-1]+=g*p1; r[0,-1]=r[-1,0]=w*(p1*(1-p1))**.5; return r
print("2. examples: R, share of the peak, multiple of equilibrium, gain at the best times")
ln2=np.log(2)
for nm,N,n,p1,w,g,x0 in [("A",2,1,.02,0,1,ln2),("B",2,1,.02,.1,1,ln2),("E",5,1.5,.04,.75,.75,2*ln2),("F mixing 1",5,1.5,.02,1,1,1.4),("G mixing 1/4",5,1.5,.05,.25,.25,1.4),("C",3,.1,.5,1,1,4*ln2),("D",5,.1,.5,1,1,4*ln2)]:
    r=state(N,p1,w,g); l=2*n+1; one=np.diag([1-p1,p1]).astype(complex); eq=N*4/(l*l*(l*l-1))
    f=lambda x:qfi(*chan(r,N,n,x/l)); G=lambda x:N*qfi(*chan(one,1,n,x/l))
    def mx(u):
        o=minimize_scalar(lambda x:-u(x),bounds=(.2,4),method='bounded'); return max(-o.fun,eq)
    a,b=mx(f),mx(G); print(f"   {nm}: R={f(x0)/G(x0):.5f} F/peak={f(x0)/a:.3f} F/equilibrium={f(x0)/eq:.2f} gain={a/b:.5f}")
print("3. late times, random states with diagonal reduced states, N=3: (F-Fprod)/eta^2 against A(t+g/2)^2-(J/v)C")
def randdiag(N,rng):
    G=rng.normal(size=(2**N,)*2)+1j*rng.normal(size=(2**N,)*2); r=G@G.conj().T; r/=np.trace(r).real
    par=np.array([bin(k).count('1')%2 for k in range(2**N)]); return r*(par[:,None]==par[None,:])
def pair(r,N,i,j):
    X=r.reshape([2]*(2*N)); a=list(range(N)); b=[k+N if k in(i,j) else k for k in a]
    return np.einsum(X,a+b,[i,j,i+N,j+N]).reshape(4,4)
n=.4;l=2*n+1;s_=n/l;v=s_*(1-s_);J=1/l**4/v;g_=(1-2*s_)/l**2/v
r=randdiag(3,np.random.default_rng(3)); A=C=0
for i,j in((0,1),(0,2),(1,2)):
    q=pair(r,3,i,j); A+=4*(2*abs(q[1,2])**2/v+4*abs(q[0,3])**2/(1-2*v)); d=np.diag(q).real; C+=2*(d[3]-(d[2]+d[3])*(d[1]+d[3]))
for t in(4,6,8):
    e_=np.exp(-l*t); F=qfi(*chan(r,3,n,t)); G=sum(qfi(*chan(red(r,3,i),1,n,t)) for i in range(3)); a,b=(F-G)/e_**2,A*(t+g_/2)**2-J/v*C; print("  ",t,a,b); assert abs(a/b-1)<.02
print("4. maximally mixed reduced states: F_i <= J on a grid")
for n in np.geomspace(1e-3,1e3,40):
    l=2*n+1; x=np.linspace(.01,30,500); e_=np.exp(-x); m=n/l*(1-e_)+e_/2; assert np.all(((1-(1+x)*e_)/l**2)**2/(m*(1-m))<=4/(l*l*(l*l-1))*(1+1e-9))
print("5. common-bias states: N, R at the best time, bound respected")
def beta_state(N,n,t,b=.5,w=.5,M=400):
    y,W=np.polynomial.legendre.leggauss(M); f=15/16*(1-y*y)**2*W; B=b+w*y
    s,e,ds,de=sup(n,t); q=s*(1-e)+e*B; dq=ds*(1-e)-s*de+de*B
    k=np.arange(N+1); lp=np.log(f)[:,None]+(gammaln(N+1)-gammaln(k+1)-gammaln(N-k+1))+k*np.log(q)[:,None]+(N-k)*np.log1p(-q)[:,None]
    P=np.exp(lp); p=P.sum(0); d=(P*(k/q[:,None]-(N-k)/(1-q)[:,None])*dq[:,None]).sum(0); F=np.sum(d*d/np.maximum(p,1e-300))
    m=s*(1-e)+e*b; dm=ds*(1-e)-s*de+de*b; return F,N*dm**2/m/(1-m),(10*dm**2/w**2+5*de**2)/e**2
for N in(10,100,1000,10000):
    o=minimize_scalar(lambda x:(lambda z:z[0]/z[1])(beta_state(N,.5,x)),bounds=(.1,3),method='bounded'); F,G,K=beta_state(N,.5,o.x); assert F<=K; print("  ",N,F/G)
print("6. two-qubit pure states with coherent reduced states")
def R(r,N,n,t): return qfi(*chan(r,N,n,t))/sum(qfi(*chan(red(r,N,i),1,n,t)) for i in range(N))
u=np.array([29,50,-50,-100.]);u/=np.linalg.norm(u); ph=np.exp(-1j/3); q=np.array([ph,1,1,ph])/2
print("   real amplitudes",R(np.outer(u,u).astype(complex),2,.01,1.3),"squeezed, chi=1/3",R(np.outer(q,q.conj()),2,1.5,.8))
print("7. interval certificate, all times")
import certify
from mpmath import iv
for N,n,p1,w,g,x in((5,1.5,.02,1,1,1.4),(5,1.5,.05,.25,.25,.6),(2,1,.02,.1,1,2.)):   # same formula as the density-matrix code
    X=iv.mpf(x); e_=iv.exp(-X); z=certify.qfi(N,iv.mpf(2*n+1),iv.mpf(n)/iv.mpf(2*n+1),iv.mpf(p1),iv.mpf(w),iv.mpf(g),e_,X*e_,X*e_**N,X*X*e_**N)
    assert abs(float(z.mid)/qfi(*chan(state(N,p1,w,g),N,n,x/(2*n+1)))-1)<1e-9
for c in certify.CASES: certify.certify(*c)
print("all checks passed")
