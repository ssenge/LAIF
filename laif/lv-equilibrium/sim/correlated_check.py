"""Numerical checks for uniqueness-correlated.md (not part of the proof)."""
import numpy as np, itertools, math
from scipy.special import log_ndtr
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def ell(k,S,g):
    p=(math.sqrt(1+g)+math.sqrt(1-g))/2; q=(math.sqrt(1+g)-math.sqrt(1-g))/2
    X=rng.standard_normal((k,k))/math.sqrt(S); return p*X+q*X.T
def zp(be,g): return (1+math.sqrt(1-4*g*be))/2
def G(al,K,g):
    be=K*K*al
    if be*(1+g)**2>=1: return -1/(2*K*K*(1+g))
    if al==0: return 0.
    z=zp(be,g); a=z-be/z; t=a*(1-a)/(1+g)
    return al/2*math.log(t/(t+a*a))-((1-a)**2/(1+g)+t)/(2*K*K)
def E(th,l,al,u,a,K,g):
    be=K*K*al; H=-sum(x*math.log(x) for x in (al,1-al) if x>0)
    logL=-.5*math.log(th)+u*u*l*l/(2*th)+log_ndtr(u*l/math.sqrt(th))
    return H+(1-al)*log_ndtr(-u)+al*logL+al/2*(math.log(be)-1)+th/(2*K*K)-l*a/(K*K)-((1-a)**2/(1+g)+be*u*u-a*a)/(2*K*K)-G(al,K,g)
def star(K,g):
    f=lambda u:(lambda P,p:((1+u*u)*P+u*p,P))(math.exp(log_ndtr(u)),math.exp(-u*u/2)/math.sqrt(2*math.pi))
    lo,hi=0,60
    for _ in range(100):
        m=(lo+hi)/2; F,P=f(m)
        if math.sqrt(F)/(F+g*P)>K: lo=m
        else: hi=m
    u=lo; al=f(u)[1]; z=zp(K*K*al,g); return u,al,z-K*K*al/z,z
# 1. exponent <=0 on a grid, 0 at the star; G is really the sup
for g in (-.95,-.6,-.2,.2,.6,.95):
    for r in (.5,.9,.99):
        K=r*math.sqrt(2)/(1+g); m=-9
        for al in np.linspace(.01,1,34):
            for u in np.linspace(0,6,31):
                for c in np.linspace(0,1,21):
                    a=c*K*math.sqrt(al)*u; z=(a+math.sqrt(a*a+4*K*K*al))/2
                    m=max(m,E(z*z,z,al,u,a,K,g))
            gr=max(al/2*math.log(t/(t+x*x))-((1-x)**2/(1+g)+t)/(2*K*K) for x in np.linspace(-.5,1.2,86) for t in np.geomspace(1e-7,20,80))
            assert gr<=G(al,K,g)+1e-9 and gr>=G(al,K,g)-.02/min(1,K*K),(g,K,al,gr,G(al,K,g))
        u,al,a,z=star(K,g); best=minimize(lambda v:E(math.exp(v[0]),v[1],al,u,a,K,g),[2*math.log(z)+.1,z*1.05],method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-12)).fun
        assert m<=1e-9 and abs(best)<1e-7
        print(f"gamma={g} K/Kc={r}: grid max {m:.1e}; star u*={u:.3f} alpha*={al:.3f}, exponent {best:.1e}")
# 2. concentration of (a,tau^2) at the maximiser of g (20 right-hand sides, 2 sizes)
for g in (-.6,.6):
    for k in (200,800):
        S=2*k; K=.75*math.sqrt(2)/(1+g); be=K*K*k/S; z=zp(be,g);a=z-be/z
        X=np.linalg.solve(np.eye(k)-K*ell(k,S,g),np.eye(k)[:,:20]); r2=(X**2).sum(0); aa=np.diag(X[:20])/r2; tt=1/r2-aa**2
        print(f"gamma={g} k={k}: a {aa.mean():.3f}+-{aa.std():.3f} (pred {a:.3f}), tau^2 {tt.mean():.3f}+-{tt.std():.3f} (pred {a*(1-a)/(1+g):.3f})")
# 3. density f_2(a,tau), S=4: probabilities of boxes, MC against formula
S=4;K=.8
for g in (-.5,.5):
    n=400000; p=(math.sqrt(1+g)+math.sqrt(1-g))/2; q=(math.sqrt(1+g)-math.sqrt(1-g))/2
    X=rng.standard_normal((n,2,2))/2; M=np.eye(2)-K*(p*X+q*X.transpose(0,2,1))
    x=np.linalg.solve(M,np.tile([[1.],[0.]],(n,1,1)))[...,0]; r2=(x**2).sum(1); a=x[:,0]/r2; t=np.sqrt(np.maximum(1/r2-a*a,0))
    N=4000; h=rng.standard_normal(N)/2; mp=1-K*math.sqrt(1+g)*rng.standard_normal(N)/2
    for A,T in ((.2,.1),(.7,.3),(-.3,.5)):
        d=.3; mc=np.mean((a>A)&(a<A+d)&(t>T)&(t<T+d)); s=0
        for aa in A+d*(np.arange(12)+.5)/12:
            for tt in T+d*(np.arange(12)+.5)/12:
                Psi=np.mean(abs(aa*mp-g*tt*tt-K*math.sqrt(1-g*g)*tt*h))
                s+=(1+g)**-.5*2*(S/(2*math.pi*K*K))/(aa*aa+tt*tt)*math.exp(-S/(2*K*K)*((1-aa)**2/(1+g)+tt*tt))*Psi*(d/12)**2
        print("box",g,A,T,round(mc,4),round(s,4)); assert abs(mc-s)<.05*mc+.002
# 4. enumeration, S=10: N = 1+2N_- and frequency of N!=1 below and above threshold
S=10
sub=[np.array(c) for k in range(1,S+1) for c in itertools.combinations(range(S),k)]
for g in (-.6,.6):
    for r in (.4,.7,1.5):
        K=r*math.sqrt(2)/(1+g); bad=0; T=12
        for _ in range(T):
            Gm=ell(S,S,g);N=Nm=0
            for A in sub:
                M=np.eye(len(A))-K*Gm[np.ix_(A,A)]; x=np.linalg.solve(M,np.ones(len(A)))
                if (x>0).all():
                    y=1+K*Gm[:,A]@x; y[A]=-1
                    if (y<=0).all(): N+=1; Nm+=np.linalg.det(M)<0
            bad+=N!=1; 
            if N!=1+2*Nm: print("  degree not 1 in a sample: N,N-",N,Nm)
        print("enum gamma",g,"K/Kc",r,"N!=1 in",bad,"of",T)
