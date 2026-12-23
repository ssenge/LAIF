"""V(x(t))/S along the dynamics, gamma = 0, r = 1, K = 1.1, start x = 1, one matrix per S. Writes decay.csv (columns t, S200, S800, S3200)."""
import numpy as np, sys
K=1.1; grid=np.unique(np.round(np.geomspace(.1,300,60),3)); grid=np.r_[0,grid]; cols=[]
for S in (200,800,3200):
    for seed in range(20):
        G=np.random.default_rng(seed).standard_normal((S,S))*(K/S**.5)
        x=np.ones(S)
        for n in range(12000):
            d=np.maximum(1+G@x,0)-x; x=x+.1*d
            if abs(d).max()<1e-8: break
        else: continue
        break
    else: sys.exit("no equilibrium")
    print(S,"seed",seed,"iterations",n,flush=True)
    A=x>1e-6; xs=np.where(A,x,0).astype(float); l=np.zeros(S); t=0; out=[]
    for T in grid:
        while t<T-1e-9:
            X=np.exp(l); b=1+G@X; h=min(.05,T-t)
            l=l+b*h-np.log1p(X*h*np.where(abs(b*h)>1e-6,np.expm1(b*h)/(b*h+(b==0)),1)); t+=h
        X=np.exp(l); out.append((X-xs).sum()/S-(xs[A]*(l[A]-np.log(xs[A]))).sum()/S)
    cols.append(out)
np.savetxt(sys.argv[1],np.c_[grid,np.array(cols).T],delimiter=",",header="t,S200,S800,S3200",comments="",fmt="%.6g")
