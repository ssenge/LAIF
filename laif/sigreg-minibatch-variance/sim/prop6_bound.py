"""Prop 6 remainder: exact covariance of two slices against simulation, the harmonic identity, and the size of the remainder. One core, under a minute."""
import numpy as np
rng=np.random.default_rng(0)
t=np.linspace(-5,5,17); w=np.full(17,t[1]-t[0]); w[[0,-1]]/=2; w=w*np.exp(-t**2/2); g=np.exp(-t**2/2)
tt=np.outer(t,t); W=np.outer(w,w)
def parts(s,sp,c):                                   # arrays of equal shape
    s,sp,c=[np.asarray(x,float)[...,None,None] for x in (s,sp,c)]
    q=np.exp(-s*t[:,None]**2/2); qp=np.exp(-sp*t[None,:]**2/2)
    P=q*qp*(np.cosh(tt*c)-1); Q=q*qp*np.sinh(tt*c); u=q-g[:,None]; up=qp-g[None,:]
    S=lambda x:(W*x).sum((-1,-2))
    return S(P*P+Q*Q),4*S(g[:,None]*g[None,:]*P),S(u*up*P),-2*S(g[:,None]*up*P)-2*S(u*g[None,:]*P)
def cov(N,s,sp,c):
    C,V,G,X=parts(s,sp,c); return 2*(1-1/N)*C+V/N+4*(N-1)**2/N*G+2*(1-1/N)*X
def F(N,r): C,V,_,_=parts(np.ones_like(r),np.ones_like(r),r); return 2*(1-1/N)*C+V/N
def Gam(r): r=np.asarray(r,float)[...,None,None]; return (W*tt**2*np.outer(g,g)**2*(np.cosh(tt*r)-1)).sum((-1,-2))/4
# 1. exact covariance against simulation
s,sp,c,N=1.4,.7,.6,24; L=np.linalg.cholesky([[s,c],[c,sp]]); R=60000; T=np.empty((R,2))
for i in range(0,R,5000):
    z=rng.standard_normal((5000,N,2))@L.T
    ph=(np.exp(1j*z[...,None]*t)).mean(1); T[i:i+5000]=N*(np.abs(ph-g)**2*w).sum(-1)
m=T-T.mean(0); pr=m[:,0]*m[:,1]; se=pr.std()/R**.5; ex=float(cov(N,s,sp,c)); print('cov exact %.4f sim %.4f se %.4f'%(ex,pr.mean(),se)); assert abs(ex-pr.mean())<4*se
# 2. harmonic identity by exact sphere moments: compare with sampling
def sph(n,K): a=rng.standard_normal((n,K)); return a/np.linalg.norm(a,axis=1,keepdims=True)
K=6; D=rng.standard_normal((K,K)); D=D+D.T; D-=np.eye(K)*np.trace(D)/K; D*=.4/np.abs(np.linalg.eigvalsh(D)).max()
a,b=sph(400000,K),sph(400000,K); r=(a*b).sum(1); d=((a@D)*a).sum(1); dp=((b@D)*b).sum(1)
rr=np.linspace(-1,1,2001); gi=np.interp(r,rr,Gam(rr)); x=d*dp*gi; rhs=2*(D**2).sum()/(K*(K+2))*(gi*(K*r*r-1)/(K-1)).mean()
print('harmonic lhs %.3e se %.1e rhs %.3e'%(x.mean(),x.std()/len(x)**.5,rhs)); assert abs(x.mean()-rhs)<4*x.std()/len(x)**.5
# 3. remainder over the bound without its constant. The part linear in Delta has mean 0 (rotation invariance, tr Delta = 0); it is subtracted
#    from every sample to reduce the noise, and its sample mean is checked to be 0 within the noise.
def lin(N,d,dp,e,r,h=1e-3): return (cov(N,1+h*d,1+h*dp,r+h*e)-cov(N,1-h*d,1-h*dp,r-h*e))/(2*h)
worst=[0,0]; z=0
for K in (2,4,16,64,256):
    for kind in ('spread','spike'):
        for op in (.02,.1,.5):
            if kind=='spread': ev=np.where(np.arange(K)%2==0,op,-op)
            else: ev=np.full(K,-op/(K-1)); ev[0]=op
            n=6000; a,b=sph(n,K),sph(n,K); d=(a*a)@ev; dp=(b*b)@ev; r=(a*b).sum(1); e=(a*b)@ev; fr=np.sqrt((ev**2).sum()); o=np.ones(n)
            for N in (1,2,64,4096,10**6):
                l1,l2=lin(N,d,d,d,o),lin(N,d,dp,e,r)
                z=max(z,abs(l1.mean())/(l1.std()/n**.5+1e-15),abs(l2.mean())/(l2.std()/n**.5+1e-15))
                dg=abs((cov(N,1+d,1+d,1+d)-F(N,o)-4*N*d*d*Gam(1.)-l1).mean())/(fr**2/K**2+N*fr**3/K**3)
                of=abs((cov(N,1+d,1+dp,r+e)-F(N,r)-4*N*d*dp*Gam(r)-l2).mean())/(fr**2/K**2+N*fr**3/K**3.5)
                worst=[max(worst[0],dg),max(worst[1],of)]
    print('K',K,'largest ratio so far: equal directions %.2f, different directions %.2f; linear part %.1f standard errors'%(*worst,z))
assert max(worst)<3 and z<4.5
