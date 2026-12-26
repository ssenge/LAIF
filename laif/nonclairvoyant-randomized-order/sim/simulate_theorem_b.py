"""Independent fluid event simulator of H_B (scalar event loop, exact events) + tests of Theorem B."""
import numpy as np, sys, time
from scipy.integrate import quad
from scipy.optimize import brentq
K2=1+quad(lambda s:max(s**-4,.5*(2/s-1/s**2)**2),1,(1+2**.5)/2)[0]+quad(lambda s:.5*(2/s-1/s**2)**2,(1+2**.5)/2,np.inf)[0]
K=K2**.5; print('K2',K2,'K',K,'K/sqrt3',K/3**.5)
def sim(p,B):
    n=len(p); e=[0.]*n; alive=list(range(n)); t=0.; M=0.; tot=0.; ph=1
    while alive:
        if ph==1:
            f=alive[0]; oth=alive[1:]
            if e[f]<M and p[f]<=M:
                t+=p[f]-e[f]; e[f]=p[f]; tot+=t; alive.pop(0)
                if p[f]<M: ph=2
                continue
            t+=max(M-e[f],0)
            y=min((p[j] for j in oth),default=float('inf'))
            M2=min(p[f],y/B if y<float('inf') else float('inf'))
            t+=(M2-M)+len(oth)*B*(M2-M)
            M=M2; e[f]=M
            for j in oth: e[j]=B*M
            fin=[j for j in alive if (p[j]<=e[j]*(1+1e-13))]
            for j in fin:
                tot+=t
                if p[j]<M*(1-1e-13): ph=2
            alive=[j for j in alive if j not in fin]
        else:
            lo=min(e[j] for j in alive)
            act=[j for j in alive if e[j]<=lo*(1+1e-13)]
            nxt=min([p[j] for j in act]+[e[j] for j in alive if e[j]>lo*(1+1e-13)])
            t+=len(act)*(nxt-lo)
            for j in act: e[j]=nxt
            fin=[j for j in act if p[j]<=nxt*(1+1e-13)]
            tot+=t*len(fin); alive=[j for j in alive if j not in fin]
    return tot
def opt(p): s=sorted(p); n=len(s); return sum((n-i)*x for i,x in enumerate(s))
def grid(Q): u=(np.arange(Q)+.5)/Q; return 1-np.sqrt(1-u)
def ER(p,b,Q=60): return np.mean([sim(p,b*q) for q in grid(Q)])/opt(p)
if __name__=='__main__':
    rng=np.random.default_rng(77); t0=time.time(); c=0; wc=-9; wr=(-9,); ratio=(0,)
    while time.time()-t0<45:
        c+=1; n=int(rng.integers(2,31)); b=10**rng.uniform(-4,0); sh=c%6
        if sh==0: p=np.exp(rng.normal(size=n)*rng.choice([.3,1,3]))
        elif sh==1: # huge fronts increasing, followers near b*front
            k=int(rng.integers(1,n)); p=np.r_[np.sort(np.exp(rng.normal(size=k)*rng.choice([0,.5,2]))),b*10**rng.uniform(-1,1)*np.ones(n-k)]
        elif sh==2: p=np.exp(np.arange(n)*rng.uniform(.05,1.2)); p=p[::-1] if rng.random()<.5 else rng.permutation(p)
        elif sh==3: p=np.ones(n); p[-1]=rng.uniform(0.001,1)
        elif sh==4: # fronts, one long job d, tiny followers
            k=int(rng.integers(1,n-1)) if n>2 else 1; p=np.r_[np.sort(rng.uniform(.9,1.1,k)),.89,np.full(n-k-1,b*10**rng.uniform(-1,1))][:n]
        else: p=np.sort(np.exp(rng.normal(size=n)*2)); i,j=rng.integers(0,n,2); p[i],p[j]=p[j],p[i]
        B=b*rng.random()+1e-9; s=sorted(p); wc=max(wc,sim(s,B)/opt(s)-1-B)
        r=ER(p,b,40); v=r-2-K/b**.5
        if v>wr[0]: wr=(v,sh,n,b)
        z=(r-2)*b**.5
        if z>ratio[0]: ratio=(z,sh,n,b)
    print('instances',c,'max cons-(1+B)',wc,'max Erob-bound',wr,'max (E-2)sqrt b',ratio)
    cR=lambda R:R*(1-(1-(R+2)/R**2)**(R/(R+2)))
    Rd=lambda c:brentq(lambda R:cR(R)-c,2.0001,1e7)
    g=lambda e:Rd(1+e)-2-K/np.sqrt(3*e)
    print('cross',brentq(g,1e-4,.1), 'cR(2)',cR(2.),[(e,Rd(1+e),e**-.5+1/6,2+K/np.sqrt(3*e)) for e in (1e-6,1e-4,1e-3,.005,.0063,.0065)])
