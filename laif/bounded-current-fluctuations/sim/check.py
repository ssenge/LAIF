"""Cross-checks for PROOF.md. Asserts only; prints one line per block."""
import itertools, numpy as np, sympy as sp
from scipy.integrate import quad
rng=np.random.default_rng(1)
# (1) HJ identity: E_l E_a - s E_a^2/2 - E = -(s/2) a'b'/(ab) E^2
a,b,bp,w=sp.symbols('a b bp w',positive=True); ap=1+bp
s=2*a*b/(b*ap-a*bp); z=1/w-1
E=a*z+b*(w-1); Ea=ap*z+bp*(w-1); El=a/w-b*w
assert sp.simplify(El*Ea-s*Ea**2/2-E+s/2*ap*bp/(a*b)*E**2)==0
print("1 identity ok")
# (2) chain variance: martingale formula + correlations = closed form
A,B,ra,rb,i=sp.symbols('A B ra rb i'); L=sp.symbols('L')
N=L-1+A+B; d=(ra-rb)/N; r=lambda k: ra-d*(A+k-1)
C=-d**2/(N-1)*(A+i-1)*(B+L-i-1)
V=(sp.summation(sp.expand(r(i)+r(i+1)-2*r(i)*r(i+1)-2*C),(i,1,L-1))+A*(ra+r(1)-2*ra*r(1))+B*(rb+r(L)-2*rb*r(L)))/N**2
g=lambda x:x*(x-1)*(2*x-1)
V2=(ra+rb-2*ra*rb)/N+(ra-rb)**2*(g(A)+g(B)-g(N))/(3*N**3*(N-1))
assert sp.simplify(V-V2)==0
print("2 chain variance closed form ok")
# (3) finite graphs. kappa=-1 exclusion, 0 independent, +1 inclusion; kmax cut-off for kappa>=0
def gen(n,c,G,rho,kap,kmax):
    """tilted generator lam->W; column = from. G,rho: (n,2) reservoirs 0(left, counted),1"""
    st=list(itertools.product(range(kmax+1),repeat=n)); ix={x:k for k,x in enumerate(st)}
    rows=[]
    for x in st:
        for u in range(n):
            for v in range(n):
                if u!=v and c[u,v]>0 and x[u]>0:
                    q=c[u,v]*x[u]*(1+kap*x[v]); y=list(x);y[u]-=1;y[v]+=1
                    if q>0: rows.append((tuple(y),x,q,0))
            for e in (0,1):
                q=G[u,e]*rho[e]*(1+kap*x[u]); y=list(x);y[u]+=1
                if q>0: rows.append((tuple(y),x,q,1 if e==0 else 0))
                q=G[u,e]*(1+kap*rho[e])*x[u]; y=list(x);y[u]-=1
                if q>0: rows.append((tuple(y),x,q,-1 if e==0 else 0))
    rows=[(ix[y],ix[x],q,k) for y,x,q,k in rows if y in ix]
    def W(l):
        M=np.zeros((len(st),)*2)
        for y,x,q,k in rows: M[y,x]+=q*np.exp(l*k); M[x,x]-=q
        return M
    return W
top=lambda M: np.linalg.eigvals(M).real.max()
def phi(n,c,G):
    M=np.diag(c.sum(1)+G.sum(1))-c; f=np.linalg.solve(M,G[:,0]); return f,(G[:,0]*(1-f)).sum()
def var(W):
    M0=W(0);h=1e-5;W1=(W(h)-W(-h))/(2*h);W2=(W(h)+W(-h)-2*M0)/h**2; n=len(M0); o=np.ones(n)
    P=np.linalg.lstsq(np.vstack([M0,o]),np.r_[np.zeros(n),1],rcond=None)[0]; J=o@W1@P
    x=np.linalg.lstsq(np.vstack([M0,o]),np.r_[-(W1@P-J*P),0],rcond=None)[0]
    return J,o@W2@P+2*o@W1@x
worst=1e9
for t in range(60):
    n=rng.integers(1,6); c=rng.random((n,n))*(rng.random((n,n))<.7); c=np.triu(c,1);
    for k in range(n-1): c[k,k+1]+=.1
    c=c+c.T; G=rng.random((n,2))*2*(rng.random((n,2))<.6); G[0,0]+=.1; G[-1,1]+=.1
    rho=rng.random(2); f,cond=phi(n,c,G); W=gen(n,c,G,rho,-1,1); Wx=gen(n,c,G,np.array([1.,0.]),-1,1)
    for l in rng.normal(size=4)*3:
        om=rho[0]*(1-rho[1])*(np.exp(l)-1)+rho[1]*(1-rho[0])*(np.exp(-l)-1); m=top(W(l))
        assert abs(m-top(Wx(np.log(1+om))))<1e-7*(1+abs(m)), "omega dependence"
        worst=min(worst,om*cond-m)
assert worst>-1e-8
print("3 exclusion on 60 random graphs: omega dependence ok, min(E-mu)=",worst)
# (3b) variance identity: Var - J coth(A/2) = 2 Delta^2 [kappa q + sum_e c_e grad_e^2 g_e], g = kappa C/Delta^2
def identity(n,c,G,rho,kap,kmax):
    """returns exact excess, right side, sum of the correlation term, q"""
    W=gen(n,c,G,rho,kap,kmax); J,v=var(W); f,cond=phi(n,c,G); D=rho[0]-rho[1]
    M0=W(0); m=len(M0); P=np.linalg.lstsq(np.vstack([M0,np.ones(m)]),np.r_[np.zeros(m),1],rcond=None)[0]
    st=np.array(list(itertools.product(range(kmax+1),repeat=n))); r=rho[1]+D*f
    Cor=np.einsum('s,sx,sy->xy',P,st,st)-np.outer(r,r)
    g=kap*Cor/D**2; bulk=np.triu(c*(f[:,None]-f[None])**2,1); s4=np.triu(c*(f[:,None]-f[None])**4,1).sum()
    q=(cond-s4-(G[:,0]*(1-f)**4).sum()-(G[:,1]*f**4).sum())/3; S=(bulk*g).sum()
    assert abs(J-D*cond)<1e-6
    return v-cond*(rho[0]+rho[1]+2*kap*rho[0]*rho[1]), 2*D**2*(kap*q+S), S, q
c2=np.array([[0,1.],[1,0]])
ex,rhs,S,q=identity(2,c2,np.eye(2),np.array([1.,0.]),-1,1)
assert abs(ex+15/81)<1e-5 and abs(rhs+15/81)<1e-9 and abs(q-8/81)<1e-9 and abs(S-1/162)<1e-9
wq=0; worst=0
for t in range(60):
    n=rng.integers(1,6); c=np.triu(rng.random((n,n))*(rng.random((n,n))<.7),1)
    for k in range(n-1): c[k,k+1]+=.1
    c=c+c.T; G=rng.random((n,2))*2*(rng.random((n,2))<.6); G[0,0]+=.1; G[-1,1]+=.1
    ex,rhs,S,q=identity(n,c,G,rng.random(2),-1,1); worst=max(worst,abs(ex-rhs)); wq=max(wq,S/q)
    assert abs(ex-rhs)<2e-5 and 0<=S+1e-12 and S<q
ex,rhs,S,q=identity(2,c2,np.array([[1.,.4],[.3,1.]]),np.array([.3,.1]),1,24); assert abs(ex-rhs)<2e-5 and ex>0
print("3b variance identity: exclusion on 60 random graphs, max error",worst,"max (correlation term)/q",wq,"; inclusion two sites ok")
# one-site and two-site inclusion, exact variance vs cut-off chain
for n,kmax in((1,60),(2,24)):
    c=np.zeros((n,n)); 
    if n==2:c[0,1]=c[1,0]=1
    G=np.zeros((n,2));G[0,0]=1;G[-1,1]=1; ra_,rb_=.3,.1
    J,v=var(gen(n,c,G,(ra_,rb_),1,kmax)); R=n+1; bound=(ra_+rb_+2*ra_*rb_)/R
    print("4 inclusion sites",n,"J",J,"Var",v,"bound",bound,"excess/(ra-rb)^2",(v-bound)/(ra_-rb_)**2)
    assert v>bound
# (5) additivity functional, monotone branch, s non-quadratic and s convex
for s_ in (lambda u:2+np.sin(2*u),lambda u:.3+2*np.sqrt(1e-3+(u-.5)**2),lambda u:1.5*u+.2,lambda u:2*u*(1-u)+.01):
    I=quad(lambda u:1/s_(u),0,.9,limit=200)[0]; J=.9; al=J/(1-np.exp(-2*I)); be=al-J
    sm=max(s_(np.linspace(0,.9,2001)))
    for k in np.r_[-np.linspace(.01,.98,15)/sm,np.logspace(-2,3,15)]:
        ph=quad(lambda u:1/np.sqrt(1+k*s_(u)),0,.9,limit=200)[0]
        l=quad(lambda u:(1/np.sqrt(1+k*s_(u))-1)/s_(u),0,.9,limit=200)[0]
        assert -k*ph**2/2<=al*np.expm1(l)+be*np.expm1(-l)+1e-9
print("5 additivity branch ok")
