"""Share of samples with an uninvadable equilibrium near the iteration, for growing S (functions of equilibrium.py). Two failures are told apart: the iteration diverges, or the active-set steps do not settle."""
import sys, numpy as np
sys.argv=[sys.argv[0]]+sys.argv[1:]
from equilibrium import theory
rng=np.random.default_rng(9)
for K,plan in ((1.2,((400,30),(800,16),(1600,8))),(1.35,((100,60),(400,40),(800,24),(1600,12),(3200,5))),(1.5,((400,20),(800,12),(1600,6)))):
    print('K %.2f theory phi %.3f'%(K,theory(K)[1]),flush=True)
    for S,n in plan:
        ok=div=0; P=[];E=[]
        for _ in range(n):
            M=(K/S**.5)*rng.normal(size=(S,S)).astype(np.float32); u=np.ones(S,np.float32); bad=False
            for _ in range(600):
                u=1+M@np.maximum(u,0)
                if np.abs(u).max()>1e5: bad=True; break
            if bad:
                div+=1; continue
            for _ in range(30):
                d=u>0; I=np.flatnonzero(d); B=np.eye(len(I))-M[np.ix_(I,I)]; x=np.linalg.solve(B.astype(float),np.ones(len(I))); w=1+M[:,I]@x; w[I]=x
                if ((w>0)==d).all(): ok+=1; P.append(d.mean()); E.append(np.linalg.eigvals(-B).real.max() if S<=1600 else np.nan); break
                u=w
        print('  S %4d: found %d/%d, iteration diverged %d, phi %.3f, rightmost edge max %.3f'%(S,ok,n,div,np.mean(P) if P else np.nan,max(E) if E else np.nan),flush=True)
