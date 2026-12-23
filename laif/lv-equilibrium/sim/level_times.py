# times at which |x|^2/S passes the levels 10, 1e2, 1e4, 1e6, 1e9, for rates 1 and starts uniform in [0.5,1.5], one matrix per case;
# second output: smallest value of the ratio in (3) of growth-in-bounded-time.md for t >= 1 (None if the last level is passed before)
import numpy as np
def run(g,K,S,seed,T=40):
    r=np.random.default_rng(seed); A=r.normal(size=(S,S))/np.sqrt(S); p=(np.sqrt(1+g)+np.sqrt(1-g))/2; q=(np.sqrt(1+g)-np.sqrt(1-g))/2
    G=p*A+q*A.T; x=r.uniform(.5,1.5,S); L=np.log(x); X=0*x; t=0; lev=[10,1e2,1e4,1e6,1e9]; out=[]; mn=9
    f=lambda L:1-np.exp(L)+K*(G@np.exp(L))
    while t<T and lev:
        k=f(L); h=min(.02,.05/np.abs(k).max())
        m=L+h/2*k; xm=np.exp(m); L=np.clip(L+h*f(m),-600,None); X+=h*xm; t+=h; x=np.exp(L); v=(x*x).mean()
        if t>=1: mn=min(mn,np.maximum(L-np.log(.5),0).mean()/np.sqrt((X*X).mean()))
        while lev and v>lev[0]: out.append(float(round(t,3))); lev.pop(0)
    return out,(None if mn==9 else float(round(mn,3)))
for g,K in ((0,1.7),(0,2.0),(-.5,3.4),(.5,1.3)):
    for S in (400,1600):
        o,m=run(g,K,S,1); print(g,K,S,o,m,flush=True)
        assert len(o)==5 and o[4]-o[3]<.1*(o[1]-o[0]) and (m is None or m>0)
