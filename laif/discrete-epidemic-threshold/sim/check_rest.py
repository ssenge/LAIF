"""Sharpness of (K), generation-interval law, SIRS small omega, fixed immunity, periodic SIR, numbers of the examples."""
import numpy as np
rng=np.random.default_rng(7); g=lambda u:u-1-np.log(u)
# 1. m->1,k=0: sup over s of dV/S* tends to Phi
Fun={"Poisson":lambda z:-np.expm1(-z),"tanh":np.tanh,"z/sqrt(1+z^2)":lambda z:z/np.sqrt(1+z*z)}
for n,F in Fun.items():
    err=0;mx=-9;bestr=None
    for _ in range(3000):
        zs,z=10**rng.uniform(-1.5,.7,2); Fs,f=F(zs),F(z);E,G=1-Fs,1-f;y=z/zs
        Phi=-E*np.log(G/E)-Fs*np.log(f/Fs)-Fs*g(y)
        m=1-1e-9; Ss=(1-m)/(1-m*E); I=m*Ss*Fs; s=E/G
        S1=(1-m)/Ss+m*s*G; y1=s*f/Fs
        dv=g(S1)-g(s)+m*Fs*(g(y1)-g(y)); err=max(err,abs(dv-Phi))
        if Phi>mx: mx,bestr=Phi,(zs,z)
    print("1.",n,"|dV/S*-Phi|",err,"max Phi",mx,bestr); assert err<1e-4 and (mx<1e-12)==(n=="Poisson")
# 2. generation-interval law
bad=0;mxr=0
for _ in range(3000):
    m,E=rng.uniform(.01,.999,2); th=(1+m*E)/(1+m); a=rng.uniform(-1,1)*th*.999; L=rng.integers(1,8); c=rng.dirichlet(np.ones(L)*.2)
    p=np.zeros(L+2); p[0]=1;p[1]=-m*E; p[1:L+1]-=a*c; p[2:L+2]+=a*m*c
    mxr=max(mxr,abs(np.roots(p)).max())
print("2. max |root| below threshold",mxr); assert mxr<1
for m,E in rng.uniform(.01,.999,(200,2)):
    a=1.0001*(1+m*E)/(1+m)
    assert abs(np.roots([1,-m*E,-a,a*m])).max()>1 and abs(np.roots([1,-m*E+a,-a*m])).max()>1
# 3. SIRS: inequality with omega = omega0
psi=lambda z:1/z**2-1/(4*np.sinh(z/2)**2)
worst=-9
for _ in range(1500):
    m=1-10**rng.uniform(-2,-.05);k=rng.random();b=(1-m*k)/m*10**rng.uniform(.03,1.3)
    F=lambda I:-np.expm1(-b*I)
    def eq(w):
        lo,hi=0.,1.
        for _ in range(80):
            I=(lo+hi)/2; S=(1-m*k)*I/(m*F(I)) if I>0 else 0
            lo,hi=(I,hi) if S+I+m*(1-k)*I/(1-m*(1-w))<1 else (lo,I)
        return (1-m*k)*I/(m*F(I)),I
    I0=eq(0)[1]; c0=(1-m*k)*I0*b*b*psi(b); w=(1-m)*min(1-m,c0)/(4*(2+b)); Ss,Is=eq(w); assert Is>=I0-1e-12
    x=rng.dirichlet(np.ones(3)*.6,60); S,I=np.maximum(x[:,0],1e-12),np.maximum(x[:,1],1e-12); R=1-S-I
    S1=1-m+m*S*(1-F(I))+m*w*R; I1=m*S*F(I)+m*k*I
    dv=Ss*(g(S1/Ss)-g(S/Ss))+Is*(g(I1/Is)-g(I/Is)); worst=max(worst,dv.max())
print("3. SIRS max dV at omega0",worst); assert worst<1e-12
# 4. SIRS with immunity of exactly two steps: unstable iff t>1 (m=1)
for t in np.geomspace(1e-2,30,300):
    E=np.exp(-t);F=1-E;a=t*E/F; r=abs(np.roots([1,F-a,F,F])).max(); assert (r>1)==(t>1),(t,r)
print("4. threshold R0 = 3+e/(e-1) =",3+np.e/(np.e-1))
def sirs2(b,m,T=20000):
    S,I,A,B=.5,.1,.2,.2;h=[]
    for t in range(T):
        f=-np.expm1(-b*I); S,I,A,B=1-m+m*S*(1-f)+m*B,m*S*f,m*I,m*A
        if t>=T-200:h.append(I)
    return min(h),max(h)
print("   I range, m=.999: R0~4.2",sirs2(4.2,.999),"R0~6",sirs2(6,.999),"R0~10",sirs2(10,.999))
# 5. periodic SIR: under I*(t+1)>m I*(t) V decreases; otherwise look for coexisting attractors
def per(m,k,bs,S,I,T):
    for t in range(T):
        f=-np.expm1(-bs[t%len(bs)]*I); S,I=1-m+m*S*(1-f),m*S*f+m*k*I
    return S,I
cnt=0;wp=-9;multi=[]
for _ in range(260):
    m=1-10**rng.uniform(-2,-.3);k=rng.random();T=rng.integers(2,7); b0=(1-m*k)/m*10**rng.uniform(.1,1); bs=b0*np.exp(rng.uniform(0,.9)*rng.normal(size=T))
    n=T*(2400//T); S,I=per(m,k,bs,.5,.1,n); P=[(S,I)]
    for t in range(T): P.append(per(m,k,[bs[t]],*P[-1],1))
    if I<1e-6 or abs(P[T][1]/I-1)>1e-9 or not all(P[t+1][1]>m*P[t][1] for t in range(T)): continue
    cnt+=1
    for t in range(T):
        s,y=np.exp(rng.normal(size=(2,50))*rng.uniform(.01,2)); S0,I0=P[t];S1,I1=P[t+1]
        x=per(m,k,[bs[t]],s*S0,y*I0,1); dv=S1/I1*g(x[0]/S1)+g(x[1]/I1)-S0/I0*g(s)-g(y); wp=max(wp,dv.max())
print("5. periodic cases",cnt,"max dV",wp); assert wp<1e-12
# 6. numbers for the fear-response and cooperative examples
for name,F,dF,m,b in [("fear",lambda z:-np.expm1(-z*np.exp(-z)),lambda z:np.exp(-z*np.exp(-z))*np.exp(-z)*(1-z),.9,60),("coop",lambda z:-np.expm1(-z-2*z*z),lambda z:np.exp(-z-2*z*z)*(1+4*z),.99,3)]:
    f=lambda z:b*m*(1-m)*F(z)/(1-m*(1-F(z)))-z
    zz=np.geomspace(1e-6,b,200001);v=f(zz);ix=np.where(np.sign(v[1:])!=np.sign(v[:-1]))[0]
    for i in ix:
        z=zz[i];E=1-F(z);a=z*dF(z)/F(z);print("6.",name,"R0",b*m,"z*",z,"E",E,"a",a,"flip below",-(1+m*E)/(1+m),"NS above",1/m,"|roots|",abs(np.roots([1,-m*E-a,a*m])))
