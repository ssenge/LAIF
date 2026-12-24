"""Leaky spiking network for: minimize lam/2 |y|^2 + b.y subject to G y >= h, with lam = 1 and |G_i| = 1. Spike times are computed in closed form.
Checks at every spike: |y - y*|^2 falls at least like exp(-2 lam t) between spikes and grows by at most al^2 at a spike. Prints the largest error for 7 <= t <= 14 and its ratio to the spike size al."""
import numpy as np
from scipy.optimize import nnls, brentq
rng=np.random.default_rng(1)
def solve(G,h,b,lam):
    # dual: min_r>=0 |G^T r - b|^2/(2lam) - h.r  by projected coordinate descent
    Q=G@G.T/lam; q=G@b/lam+h; r=np.zeros(len(h))
    for _ in range(200000):
        o=r.copy()
        for i in range(len(h)): r[i]=max(0,r[i]-(Q[i]@r-q[i])/Q[i,i])
        if abs(r-o).max()<1e-13: break
    return (G.T@r-b)/lam, r
rows=[]
for p in range(12):
    M=int(rng.integers(2,5)); N=int(rng.integers(M,3*M+1)); lam=1.
    G=rng.normal(size=(N,M)); G/=np.linalg.norm(G,axis=1)[:,None]
    yh=rng.normal(size=M); s=.5; h=G@yh-s-rng.exponential(1,N)*(rng.random(N)<.5); b=-lam*yh+3*rng.normal(size=M)
    ys,r=solve(G,h,b,lam); assert (G@ys-h).min()>-1e-6 and abs(r*(G@ys-h)).max()<1e-5
    out=[]
    for al in (.2,.05,.0125,.003125):
        y=yh.copy(); t=0; E=[]; T=14; n=0; inf=-b/lam; bad=0
        while t<T:
            a=G@inf-h; c=G@(y-inf)          # G y-h = a + c e^{-lam u}
            with np.errstate(all='ignore'): u=np.where((a<0)&(c>0),np.log(np.maximum(-c/a,1))/lam,np.inf)
            u=np.maximum(u,0); i=int(u.argmin())
            if t+u[i]>T: break
            e0=y-ys; y=inf+(y-inf)*np.exp(-lam*u[i]); t+=u[i]; e1=y-ys
            bad=max(bad,e1@e1-np.exp(-2*lam*u[i])*(e0@e0))
            k=0
            while True:
                e1=y-ys; y=y+al*G[i]; n+=1; k+=1; e2=y-ys; bad=max(bad,e2@e2-e1@e1-al*al)
                if t>7: E+= [np.linalg.norm(e1),np.linalg.norm(e2)]
                v=G@y-h; i=int(v.argmin())
                if v[i]>1e-12: break
                assert k<10**6
        assert bad<1e-6,bad
        out.append(max(E) if E else 0)
    print(M,N,'exc' if (G@G.T).min()<0 else 'inh','active',int((r>1e-7).sum()),'max err',np.round(out,5),'/alpha',np.round(np.array(out)/[.2,.05,.0125,.003125],2))
