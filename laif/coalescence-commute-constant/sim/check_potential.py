"""Checks every step of Section 3 of the README on random reversible chains."""
from lib import *; from scipy.integrate import quad; import time
from numpy.polynomial.laguerre import laggauss
z,wt=laggauss(120)
hc=lambda x:2*np.sum(wt*(1+2*x*z)**-.5)      # int_0^inf e^{-v/2}(1+xv)^{-1/2}dv, v=2z
I1=quad(lambda v:np.exp(-v/2)*(1+v)**-.5,0,np.inf,epsabs=1e-13)[0]
c=1/I1; print('c =',c,' 1/c =',I1); assert abs(hc(1)-I1)<1e-7
h=lambda s:c*hc(1-2*s)
# J(s)=1/2 int_0^s h = (c/2) int e^{-v/2} (sqrt(1+v)-sqrt(1+(1-2s)v))/v dv
J=lambda s:.5*c*2*np.sum(wt*(np.sqrt(1+2*z)-np.sqrt(1+2*(1-2*s)*z))/(2*z))
for s in np.linspace(0,.5,51):                # ODE and monotonicity
    x=1-2*s; dh=c*2*np.sum(wt*2*z*(1+2*x*z)**-1.5)  # dh/ds
    assert abs((1-s)*h(s)-.5*dh*x*x-c)<1e-6 and dh>0 and 1-1e-7<=h(s)<=2*c+1e-7
rng=np.random.default_rng(5); t0=time.time(); N=0; worst=-9; ws=0; wr=0; mn=9
while time.time()-t0<40:
    n=int(rng.integers(2,7)); sc=rng.choice([.1,1,3]); C,pi=mk(sc*rng.standard_normal(n*(n-1)//2+n),n)
    R=Rmat(C); T=R.max(); r,mu=rho2(R); Rm=R@mu
    assert r<=T/2*(1-1/n)*(1+1e-9)
    Gm=.5*(Rm[:,None]+Rm[None]-R)-r           # <xi_x,xi_y>
    assert np.diag(Gm).max()<=r*(1+1e-8)
    mn=min(mn,((Gm-np.diag(np.diag(Gm))+np.diag([9*T]*n)).min()-(r-T/2))/T)
    def f(sig): m=sig/sig.sum(); return -T*J(min(.5,max(0,(r-m@Gm@m)/T)))
    f0=f(pi)
    def Psi(a):
        sig=pi*(1-a); q=sig.sum()
        return 0. if a.all() else q*(f(sig)-f0)-c*T*q*np.log(q)
    P={}
    for b in range(2**n): P[b]=Psi(np.array([(b>>i)&1 for i in range(n)]))
    for b in range(1,2**n-1):
        g=0
        for u in range(n):
            for v in range(n):
                if (b>>u)&1 and not (b>>v)&1:
                    g+=C[u,v]/pi[u]*(P[b^(1<<u)]-P[b])+C[u,v]/pi[v]*(P[b|(1<<v)]-P[b])
        ma=sum(mu[i] for i in range(n) if (b>>i)&1); mag=1+C.sum()*T
        worst=max(worst,(g+ma)/mag)
    S=sum(P[1<<i] for i in range(n)); e=EC(C,pi); assert e<=S*(1+1e-9) and S<=c*T*(1+1e-7)
    ws=max(ws,S/T); wr=max(wr,e/T); N+=1
print(N,'chains; max (G Psi + mu(A)) scaled',worst,'(must be <= ~0); min <xi,xi>-(r-T/2) over T',mn,'; max sum Psi/T',ws,'; max EC/T',wr)
assert worst<1e-7 and mn>-1e-8
