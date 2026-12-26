# Numerical check of every inequality of Section 6 (floating point, random and grid, extreme parameters included).
import numpy as np,time
g=np.random.default_rng(11);R=g.random
def psi(X):return np.where(np.abs(X)<1e-6,1-X/2,X/np.expm1(np.where(X==0,1,X)))
def k2(X):x=np.abs(X)/2+1e-9;return np.where(x<1e-3,2*x*x/3,2*(x/np.tanh(x)-1))
# --- scalar facts
x=np.geomspace(1e-3,300,200001);C=x/np.tanh(x)
assert (C-1-x*x/(3+x)>-1e-12).all() and (2*(C-1)-(.77*2*x-1.01)>0).all() and (2*(C-1)>2*x-2-1e-12).all()
k1=lambda x:1/np.tanh(x)-x/np.sinh(x)**2      # 2k'(s), x=s/2
assert k1(1.3)*1.3<.93
t=np.geomspace(1e-8,1-1e-4,100001);assert (1-np.log(t)>np.exp(1-t)).all()
L=np.log
t=np.linspace(2.3,2.75,4001);N0=.99-t+1.77*L(t);N1=2*t*(t**.5-1)**2/(t+1)+.885*L(t)**2-.99
assert (N0>.03).all() and (N0+N1/2>.03).all() and (t-3.54*(t**.5-1)<.495).all()
D=np.linspace(1.75,5.9,4001);assert (D*(D-1)/8<=2*L(1+D)).all()
t=np.geomspace(2.75,1e6,1500)[:,None];th=np.linspace(1e-6,.5,500)[None,:];h=np.expm1(th*L(t))/th;E=t-2
De=2*(h-1)+th*E*(E*(1-2*th)-2*th-1+h);assert (De>0).all();print('min Delta',De.min())
# --- parameters: p,q<2, J<=1, r>2
def params(n,smax=2.):
    out=[]
    while len(out)<n:
        p,q=2*R(2)**g.choice([.2,1,3],2);J=g.choice([1,1-1e-3,R()]);c=J*(2-p)*(2-q)/(p*q)
        if c>=1:c=1-10**g.uniform(-6,0)
        if min(p,q,c)<1e-7:continue
        lo=max((2-p)/q,c*p/(2-q) if smax>1.5 else (c*p/(1-q) if q<1 else np.inf))   # a>(2-p)/q <=> r>2 ; s<smax
        if not np.isfinite(lo):continue
        a=lo*(1+10**g.uniform(-4,4));out.append((p,q,a,c/a))
    return out
def data(p,q,a,b):
    c=a*b;mu=(p+q+np.sqrt((p-q)**2+4*c*p*q))/2;al=c*p*q/(mu-q);lam=q-al;return c,mu,lam,al,a*q
mn=np.inf;w1=w2=0;w3=-9;n=nz=0;t0=time.time()
for smax in(1.,2.):
  for p,q,a,b in params(9000,smax):
    c,mu,lam,al,be=data(p,q,a,b);s=q+b*p;th=al/be
    if mu>2+1e-9 or lam<=1e-9:continue
    assert th<1+1e-9
    if al*(1-th)>1:continue
    N=1500;u=g.normal(size=N)*g.choice([.01,.1,1,10],N);u=np.minimum(u,6);t=np.exp(u)
    B=be*np.expm1(th*u)+10**g.uniform(-9,2,N)*g.integers(0,2,N)       # Z<=0
    D=t-1;y=(mu-q)/(2-q);X=-p*D-B;tau=1+B/be;eps=2-mu;e=eps*(1+al/(2-q));w=B-y*al*D
    ok=np.abs(u)>1e-3;Om=2-p+B+k2(X)-al*t*tau*y/(1+y*th*D)
    Os=k2(X)+e+w*(1-y*th)/(1+y*th*D)
    S=1+np.abs(X)+t;w1=max(w1,(np.abs(Om-Os)/(S*(1+B.clip(0)))).max())
    up=(t>1)&ok;mn=min(mn,(Om/np.minimum(D*D,1))[up].min(initial=9));mu_=min(globals().get("mu_",9),(Om/np.minimum(D*D,1))[up].min(initial=9))
    dn=(t<1)&ok&(w>0);mn=min(mn,(Os/np.minimum(D*D,1))[dn].min(initial=9))
    dn=(t<1)&ok&(w<=0);mn=min(mn,((psi(X)/t-1)/np.minimum(D*D,1))[dn].min(initial=9))
    # direct: DV<0 on Z<=0, y<=e^(s-1)
    v=tau*q;j=(v<=(s if s<=1 else np.exp(s-1)))&ok&(X<600);xx=p*t[j];yy=v[j];X_=X[j];Y=-q*(tau[j]-1)-b*p*D[j]
    d1=xx*np.expm1(X_);d2=yy*np.expm1(Y);G=b*X_**2+a*Y**2;l1=p*t[j]/psi(X_);l2=yy/psi(Y)
    DV=b*(d1*d1-2*X_*d1)+a*(d2*d2-2*Y*d2)+2*c*d1*d2;DL=-(b*l1*(2-l1)*X_**2-2*c*l1*l2*X_*Y+a*l2*(2-l2)*Y*Y)
    if j.any():
        w2=max(w2,(np.abs(DV-DL)/(G*(1+l1*l1+l2*l2)+1e-300)).max());kk=(xx>1e-3*p);w3=max(w3,(DV/G)[kk].max(initial=-9));n+=j.sum()
    # invariance: z<=0 => Z(Fw)<=0 when lam*y<=q
    if lam*max(np.exp(s-1) if s>1 else s,0)<=q:
        ta=np.exp(g.uniform(-6,np.log((s if s<=1 else np.exp(s-1))/q),N));tt=1+be/al*(ta-1)-10**g.uniform(-9,3,N);m=tt>0
        Z1=al*(np.log(tt[m])-lam*(tt[m]-1))-be*(np.log(ta[m])-lam*(ta[m]-1));nz+=m.sum()
        if m.any():assert (Z1/(1+al*tt[m]+be)).max()<1e-9,(p,q,a,b)
print('identity Omega err',w1,' min Omega/min(D^2,1) (should be >0)',mn);print('log-mean identity err',w2,' max DV/(bX^2+aY^2) (should be <0)',w3,' states',n,nz,'min for t>1:',mu_,'time %.0f'%(time.time()-t0))
