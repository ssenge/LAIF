"""Exponent of uniqueness-general.md, Lemma 7: zero at the cavity point, negative at sampled other points.
min_p E_p(q) is convex in (theta, l, log z, w)."""
import numpy as np, math
from scipy.optimize import minimize,brentq
from scipy.special import ndtr,log_ndtr
rng=np.random.default_rng(2)
ph=lambda x:np.exp(-x*x/2)/math.sqrt(2*math.pi)
F=lambda s:(1+s*s)*ndtr(s)+s*ph(s)
def run(rho,wt,g,K,n):
    P=lambda u:wt@ndtr(rho*u); Fn=lambda u:wt@F(rho*u)
    kap=lambda u:math.sqrt(Fn(u))/(Fn(u)+g*P(u))
    us=np.concatenate([[0],np.geomspace(1e-4,1e3,3000)]);kv=np.array([kap(u) for u in us]);assert (np.diff(kv)<1e-13).all()
    u0=brentq(lambda u:kap(u)-K,0,1e6);al=P(u0);b=K*K*al;z=K*math.sqrt(Fn(u0));a0=z-b/z;m0=wt@(rho**2*ndtr(rho*u0))
    def Gf(al):
        b=K*K*al
        if b==0:return 0.
        if b>=(1+g)**-2:return -1/(2*K*K*(1+g))
        z=(1+math.sqrt(1-4*g*b))/2;a=z-b/z;t2=b-b*b/z/z
        return al/2*math.log(t2/(a*a+t2))-((1-a)**2/(1+g)+t2)/(2*K*K)
    def E(p,q):
        lt,l,lz,w=np.clip(p,-60,60);th=math.exp(lt);al,u,a,m=q;b=K*K*al;lam=u*l*rho
        X=lz+w*rho**2-.5*lt+lam**2/(2*th)+log_ndtr(lam/math.sqrt(th))-rho**2*u*u/2
        return wt@np.logaddexp(log_ndtr(-rho*u),X)-al*lz-w*m+al/2*(math.log(b)-1 if b>0 else 0)+th/(2*K*K)-l*a/K**2+(a*a-(1-a)**2/(1+g))/(2*K*K)-Gf(al)
    m2=wt@rho**2
    def val(q):
        al,u,a,m=q;y=(a+math.sqrt(a*a+4*K*K*al))/2
        v=[x for x in (minimize(E,[2*math.log(y),y,math.log(y),0],args=(q,),method='Nelder-Mead',options=dict(maxiter=400,xatol=1e-7,fatol=1e-11)).fun,E([2*math.log(y),y,math.log(y),0],q)) if x==x];return min(v)
    qs=(al,u0,a0,m0);print('g',g,'K',round(K,3),'star al,u,a,m',np.round(qs,4),'E*',val(qs),'b0',a0-max(g,0)*K*K*m0*u0**2/z)
    best=[]
    for i in range(n):
        if i%2:
            m=m2*rng.random()**2;u=u0*math.exp(rng.normal()*1.5);q=(max(rng.random(),1e-3),u,rng.random()*K*math.sqrt(m)*u,m)
        else: q=tuple(np.array(qs)*np.exp(rng.normal(size=4)*.05));q=(min(q[0],1),)+q[1:]
        best.append((val(q),)+q)
    best.sort(reverse=True);assert abs(val(qs))<1e-6 and best[0][0]<0;print('  largest min_p E:',[np.round(x,5) for x in best[:2]])
LAWS = {"half zero": ([0., 1.], [.5, .5]), "two values": ([.3, 2.], [.5, .5]), "1 percent fast": ([.1, 10.], [.99, .01])}
for name, (rho, wt) in LAWS.items():
    for g in (.5, -.5, .8, -.8):
        print(name)
        run(np.array(rho), np.array(wt), g, .95*math.sqrt(2)/(1+g), 30)
