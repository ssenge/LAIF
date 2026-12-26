"""(1) n=2 formula vs ray LP functions. (2) n jobs: event simulation of H_B, tests consistency, robustness and proof inequalities. (3) threshold vs deterministic frontier."""
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
rng=np.random.default_rng(1)
K=np.sqrt(1+quad(lambda s:max(s**-4,.5*(2/s-1/s**2)**2),1,np.inf,limit=200,epsabs=1e-12)[0]); print('K',K,'K^2/3',K*K/3)
def opt(p): p=np.sort(p); n=len(p); return float(np.sum((n-np.arange(n))*p))
# --- (1) n=2
def ex(L,t):   # extra, a=1,b=t
    if t<=1: return (0. if np.isinf(L) else t/L) if t<=L else 1-t+L
    return L if L<t else t-1+(0. if np.isinf(L) else t/L)
bad=0
for e in np.linspace(.002,.95,200):
    v=(-3*np.sqrt(e)+np.sqrt(5*e+4))/2; d=v*v; q=3*np.sqrt(e*d); L=np.sqrt(e/d)
    assert abs(q+e+d-1)<1e-12
    for t in np.r_[np.geomspace(1e-6,1,150),np.geomspace(1.0000001,1e6,150)]:
        X=(d*ex(0.,t)+q*ex(L,t)+e*ex(np.inf,t))/(1+2*t if t<=1 else 2+t); bad=max(bad,X-(d if t<=1 else e))
    x=L; r0=x/(2+x); s0=1+2*x
    for l in np.r_[0,np.geomspace(1e-6,1e6,400),np.inf]:
        G=(2+x)/2*ex(l,r0)+ex(l,s0)/(2*x); bad=max(bad,1-G)
print('n=2: worst violation upper/dual',bad)
# --- (2) H_B
def H(p,B):
    p=np.array(p,float); n=len(p); C=np.zeros(n); t=0.; M=0.; done=np.zeros(n,bool); el=np.zeros(n); mism=False
    for f in range(n):          # phase 1
        rest=np.arange(f+1,n); lam=B*M
        y=p[rest].min() if len(rest) else np.inf
        if p[f]<=M:                       # completes below or at M, alone
            t+=p[f]-lam; done[f]=1; C[f]=t; el[f]=p[f]; el[rest]=lam
            if p[f]<M: mism=True; break
            continue
        stop=min(p[f],y/B)
        t+=(M-lam)+(stop-M)*(1+B*len(rest)); 
        # front moved lam->stop, others lam->B*stop
        M=stop; el[f]=stop; el[rest]=B*stop
        if y/B<=p[f]:
            mism=True
            for j in rest:
                if p[j]<=B*stop*(1+1e-13): done[j]=1; C[j]=t
            if stop>=p[f]: done[f]=1; C[f]=t
            break
        done[f]=1; C[f]=t
    if mism:                              # phase 2: SETF
        lv=np.unique(np.r_[p[~done],el[~done]])
        for lo,hi in zip(lv[:-1],lv[1:]):
            act=np.where((~done)&(el<=lo*(1+1e-14)))[0]
            if len(act)==0: continue
            t+=len(act)*(hi-lo); el[act]=hi
            for j in act:
                if p[j]<=hi: done[j]=1; C[j]=t
    assert done.all(); return C.sum()
Q=400; u=(np.arange(Q)+.5)/Q; Bq=1-np.sqrt(1-u)     # quantiles of min(U1,U2)
def Er(p,bs): return np.mean([H(p,bs*b) for b in Bq])/opt(p)
wc=-9; wr=-9; mb=-9
for it in range(700):
    n=rng.integers(2,25); bs=10**rng.uniform(-3,0); B=bs*rng.random()
    p=np.exp(rng.normal(size=n)*rng.choice([.3,1,3]))
    wc=max(wc,H(np.sort(p),B)/opt(p)-1-B)
    if it%2:  # adversarial shape
        k=rng.integers(1,n); a=np.sort(p[:k]); p=np.r_[a,np.full(n-k,a[-1]*bs*10**rng.uniform(-1.5,.5))*np.exp(.1*rng.normal(size=n-k))]
    m=H(p,B); mb=max(mb,m/opt(p)-2-1/np.sqrt(B))
    if it<250: wr=max(wr,Er(p,bs)-2-K/np.sqrt(bs))
print('max of cons-(1+B)',wc,' rob single B -(2+B^-.5)',mb,' E rob -(2+K/sqrt b*)',wr)
# structured worst: k ones scaled, N followers
for bs in [1e-2,1e-3,1e-4]:
    best=(0,)
    for k in [1,2,3,5,8]:
        for z in [1.5,3,6,12]:       # a/m0
            y=bs/z
            for f in [.7,1,1.4]:
                N=int(max(1,f*np.sqrt(k*(k+1)/y)))
                if N>1500: continue
                best=max(best,(Er(np.r_[np.ones(k),np.full(N,y)],bs)*np.sqrt(bs),k,z,N)) if k*N<4000 else best
    print('b*',bs,'best ratio*sqrt(b*)',best,'proved',K+2*np.sqrt(bs))
# --- (3)
cR=lambda R:R*(1-(1-(R+2)/R**2)**(R/(R+2)))
def Rdet(c): return brentq(lambda R:cR(R)-c,2+1e-9,1e6)
f=lambda e:Rdet(1+e)-(2+K/np.sqrt(3*e))
e0=brentq(f,1e-5,.3); print('eps0',e0)
for e in [1e-6,1e-5,1e-4,1e-3,5e-3]: print(e,Rdet(1+e),2+K/np.sqrt(3*e))
