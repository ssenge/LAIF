"""Importance sampling of death from the all-active state, exact model, a=b=1. Mean of -(1/N) log(dP/dQ) over dying runs
bounds -(1/N) log P(death) from above (Jensen, up to the fraction of dying runs). T=0 is the J strategy."""
import numpy as np, sys, time
from numba import njit
from rate_bounds import J,J2
@njit
def run(N,p,g,T,sA,sB,sR,seed,tmax):
    np.random.seed(seed); r=1/(1+g); W=40*N; NE=int(round(p*N)); u=np.array([NE,N-NE]); n=np.zeros(2,np.int64)
    H=np.zeros((2,N),np.int64); C=np.zeros((2,2*W),np.int64); act=np.zeros(2,np.int64); S=W; t=0.; lr=0.; sg=np.array([1,-1])
    while t<tmax:
        if u[0]+u[1]+act[0]+act[1]==0: return lr/N,t,1
        A=t<T; ls=np.zeros(2);lk=np.zeros(2);lr_=np.zeros(2); tot=0.; dr=0.
        for c in range(2):
            w=sg[c]
            if A:
                k=1-np.exp(-w*sA); wr=np.exp(-k*(T-t)); uu=wr-np.exp(-(1+g)*(T-t))*r*(1-np.exp(-w*sB))
                ls[c]=np.exp(-w*sA)*wr/uu; lk[c]=g*wr/uu; lr_[c]=np.exp(-w*sA)
            else:
                e=np.exp(-w*sB); z=(g+e)/(1+g); ls[c]=e/z; lk[c]=g/z; lr_[c]=np.exp(-w*sR)
            tot+=u[c]*(ls[c]+lk[c])+n[c]*(lr_[c]+g)
            dr+=u[c]*(ls[c]+lk[c]-1-g)+act[c]*(lr_[c]-1)
        dt=np.random.exponential()/tot; t+=dt; lr-=dt*dr   # lr = -log dP/dQ
        x=np.random.random()*tot; d=0
        for c in range(2):
            h=u[c]*(ls[c]+lk[c])
            if x<h:
                j=n[c]; n[c]+=1; u[c]-=1
                if x<h*ls[c]/(ls[c]+lk[c]): d=sg[c]; lr+=np.log(ls[c])
                else: lr+=np.log(lk[c]/g)
                H[c,j]=S+d; C[c,S+d]+=1; break
            x-=h; h=n[c]*(lr_[c]+g)
            if x<h:
                j=np.random.randint(n[c]); a=H[c,j]<S
                if x<h*lr_[c]/(lr_[c]+g):
                    if not a: break
                    d=sg[c]; lr+=np.log(lr_[c])
                C[c,H[c,j]]-=1
                if a: act[c]-=1
                H[c,j]=S+d; C[c,S+d]+=1; break
            x-=h
        if d==1:                       # levels S (old) become active
            act[0]+=C[0,S]; act[1]+=C[1,S]; S+=1
        elif d==-1:                    # levels S-1 become inactive; the spiker sits at S-1 and was not counted
            S-=1; act[0]-=C[0,S]-(c==0); act[1]-=C[1,S]-(c==1)
    return lr/N,t,0
if __name__=="__main__":
    p,g=float(sys.argv[1]),float(sys.argv[2]); s0,j=J(p,1,1,g); T,j2,x=J2(p,1,1,g); print(f"p={p} g={g} J={j:.4f} J2={j2:.4f} T={T:.3f} s={x} s0={s0:.3f}")
    t0=time.time(); pick=None
    for N in [10**3,10**4,10**5,10**6]:
        for name,TT,sa,sb in [("J ",0.,0.,s0),("J2",T,x[0],x[1])]:
            best=None; R=max(1,min(10,10**5//N))
            for eA in ([0.] if TT==0 else [.2,.5,1.]):
                for eB in ([.5] if TT==0 else [2.,5.,10.]):
                  for sR in ([sb] if TT==0 else [sa,(sa+sb)/2,sb]):
                    if N==10**6 and TT and (eA,eB,sR)!=pick: continue
                    sc=N**(-1/3); B=sb+eB*sc; q=[run(N,p,g,TT,sa-eA*sc,B,sR,k,60.) for k in range(R)]
                    ok=[z[0] for z in q if z[2]]
                    if len(ok)*2>=R and (best is None or np.mean(ok)<best[0]): best=(round(float(np.mean(ok)),4),len(ok)/R,eA,eB,sR)
            if TT and best: pick=best[2:]
            print(N,name,best,f"{time.time()-t0:.0f}s",flush=True)
