"""Counterexamples and local scans."""
import numpy as np
from fractions import Fraction as Fr
rng=np.random.default_rng(5)
# 1. SEIR, one latent + one infectious step, F=min(bI,1), exact rationals: char. poly q(l)=l^2(l-mE)-a(l-m), q(-1)>0 => root<-1
m,b=Fr(9,10),Fr(10); S=1/(b*m*m); E=(1-(1-m)/S)/m; I=(1-E)/b; X=I/m
assert (1-m+m*S*E,m*S*(1-E),m*X)==(S,X,I) and 0<b*I<1
q=lambda l:l*l*(l-m*E)-(l-m); print("1. R0",b*m*m,"S,E*,I",S,X,I,"q(-1)=",q(-1)); assert q(Fr(-1))>0
s,x,i=float(S)*1.001,float(X),float(I)
for t in range(4000):
    f=min(10*i,1.); s,x,i=.1+.9*s*(1-f),.9*s*f,.9*x
    if t>=3994: print("   ",round(s,6),round(x,6),round(i,6))
# 1b. same with infectious persistence k=0.05 (primitive), smooth F=tanh
def orbit(F,m,k,b,T=20000,lat=True,z0=(.3,.05,.02)):
    s,x,i=z0;r=[]
    for t in range(T):
        f=F(b*i); s,x,i=(1-m+m*s*(1-f),m*s*f,m*x+m*k*i) if lat else (1-m+m*s*(1-f),0,m*s*f+m*k*i)
        if t>=T-6: r.append((round(s,5),round(i,6)))
    return r
print("1b. tanh, k=.05",orbit(np.tanh,.98,.05,30)); print("    Poisson same",orbit(lambda z:-np.expm1(-z),.98,.05,30))
# 2. SIR (no latency) with cooperative force, k=0; 3. fear response
print("2. SIR F=1-exp(-z-2z^2)",orbit(lambda z:-np.expm1(-z-2*z*z),.99,0,3,lat=False))
print("3. SIR F=1-exp(-z e^-z)",orbit(lambda z:-np.expm1(-z*np.exp(-z)),.9,0,60,lat=False))
# 4. SIRS, immunity of exactly L steps, one infectious step, no mortality: roots of l^L(l^2-(E+a)l+a)-F, other than 1
for L in range(1,13):
    best=(0,)
    for t in np.geomspace(1e-3,30,400):
        E=np.exp(-t);F=1-E;a=t*E/F; p=np.zeros(L+3); p[0:3]=[1,-(E+a),a]; p[-1]-=F
        r=np.roots(p); r=np.delete(r,np.argmin(abs(r-1))); best=max(best,(abs(r).max(),t))
    print("4. L",L,"max |root|",best)
# 5. frequency dependence I/N with disease death: spectral radius at the endemic equilibrium
def mp(v,m,k,d,b):
    s,i,r=v; f=-np.expm1(-b*i/(s+i+r)); return np.array([1-m+m*s*(1-f),m*s*f+m*k*i,m*r+m*d*i])
w=(0,);c=0
for _ in range(2500):
    m=1-10**rng.uniform(-2,-.05); k=rng.random()*(rng.random()<.6); d=(1-k)*rng.random()*(rng.random()<.6); b=(1-m*k)/m*10**rng.uniform(.05,2)
    # equilibrium: z=b I/N ; solve by bisection on z
    def res(z):
        F=-np.expm1(-z); s=(1-m)/(1-m*(1-F)); i=m*s*F/(1-m*k); r=m*d*i/(1-m); return b*i/(s+i+r)-z,(s,i,r)
    lo,hi=1e-12,b
    if res(lo)[0]<=0: continue
    for _ in range(60):
        z=(lo+hi)/2
        lo,hi=(z,hi) if res(z)[0]>0 else (lo,z)
    v=np.array(res(lo)[1]); J=np.array([(mp(v+h,m,k,d,b)-mp(v-h,m,k,d,b))/2e-6 for h in 1e-6*np.eye(3)]).T
    c+=1; w=max(w,((abs(np.linalg.eigvals(J)).max()-1)/(1-m),m,k,d,b))
print("5. freq dep + death:",c,"equilibria, max (rho-1)/(1-m)",w)
