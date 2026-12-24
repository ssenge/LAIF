"""Network II with excitation: identity w = v + v' - d, bound w_i >= 1 - Q_i at spikes, size of y = t A x* - A k.
Default: 58 problems up to t = 300. With the argument long: five slow problems up to t = 2400 to 20000 (about 20 minutes)."""
import sys
import numpy as np, math
rng=np.random.default_rng(7)
def lasso(C,d):
    x=np.zeros(len(d))
    for _ in range(200000):
        x0=x.copy()
        for i in range(len(d)): x[i]=max(0,x[i]+d[i]-C[i]@x)
        if abs(x-x0).max()<1e-14: break
    return x
def net(A,s,lam,T):
    n=A.shape[1]; C=A.T@A; d=A.T@s-lam; xs=lasso(C,d); mu=C@xs-d; assert mu.min()>-1e-9
    O=C-np.eye(n); v=np.zeros(n); g=np.zeros(n); k=np.zeros(n); t=0.; Q=np.maximum(d,0)+np.maximum(O,0).sum(1)
    Ax=A@xs; R=0; half=0; worst=9; smax=0; vmin=0; ns=0; tr=[]; nxt=75.
    while t<T:
        G=O@g; h=min(.05,T-t)
        val=lambda u:v+d*u-G*(-math.expm1(-u))
        # latest safe end: local maxima (v''=G e^-u<0) are put on the grid
        pts=[h]+[math.log(G[i]/d[i]) for i in range(n) if d[i]*G[i]>0 and G[i]<0 and 0<math.log(G[i]/d[i])<h]
        hit=None
        for u in sorted(pts):
            if val(u).max()>=1: hit=u;break
        if hit is None: u=h; sp=[]
        else:
            lo,hi=0.,hit
            for _ in range(60):
                m=(lo+hi)/2
                if val(m).max()>=1: hi=m
                else: lo=m
            u=hi; sp=np.where(val(u)>=1-1e-12)[0]
        v=val(u); g=g*math.exp(-u); t+=u; vd=d-O@g
        w=d*t-C@k; assert abs(w-(v+vd-d)).max()<1e-6*(1+t)
        R=max(R,np.linalg.norm(t*Ax-A@k)); 
        for i in sp:
            w=d*t-C@k; worst=min(worst,w[i]-1+Q[i]); k[i]+=1; v[i]-=1; g[i]+=1; ns+=1
        R=max(R,np.linalg.norm(t*Ax-A@k)); smax=max(smax,g.max()); vmin=min(vmin,v.min())
        if t>=nxt: tr.append((round(t),round(float(np.linalg.norm(t*Ax-A@k)),1),round(R,1),round(float(g.sum()),1))); nxt*=2
    return R,tr,worst,smax,vmin,ns,(xs>1e-9).sum(),xs.sum()
LONG={7:20000.,40:20000.,11:4800.,31:2400.,34:2400.}
long="long" in sys.argv; num=0
for r in range(60):
    m=int(rng.integers(2,6)); n=int(rng.integers(m,3*m+1)); A=rng.normal(size=(m,n))
    if r%3==1: A+=2*rng.normal(size=(m,1))*rng.choice([-1,1],n)      # strongly correlated columns
    A/=np.linalg.norm(A,axis=0)
    if r%2: A=np.hstack([A,-A])
    s=rng.normal(size=m)*rng.choice([.5,2,6]); lam=float(rng.choice([.003,.03,.3]))
    if (A.T@s-lam).max()<=0 or (long and r not in LONG): continue
    R,tr,wo,sm,vm,ns,p,X=net(A,s,lam,LONG[r] if long else 300.); num+=1
    assert wo>-1e-7
    print(r,A.shape,"lambda",lam,"X %.1f"%X,"max |y| %.2f"%R,"min w_i-1+Q_i %.3f"%wo,"spikes",ns,"(t, |y|):",[(a,float(b)) for a,b,_,_ in tr],flush=True)
print(num,"problems, all checks hold")
