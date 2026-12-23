"""Smallest singular value of I - K D_t G along u^{s+1} = 1 + K G (u^s)_+, D_t = 1(u^t > 0), against the same with D independent of G (same fraction),
and the relative step |x^{t+1}-x^t|/sqrt(S)."""
import numpy as np
rng=np.random.default_rng(11)
sm=lambda A:np.linalg.svd(A,compute_uv=False)[-1]
T=(1,2,4,8,16,32,64)
for K in (.9,1.2,1.3):
    for S,n in ((200,6),(400,4),(800,2)):
        R=[];Z=[];Q=[]
        for _ in range(n):
            G=rng.normal(size=(S,S))/S**.5; x=np.ones(S); r=[];z=[];q=[]
            for t in range(1,65):
                u=1+K*G@x; y=np.maximum(u,0); step=np.linalg.norm(y-x)/S**.5; x=y
                if t in T:
                    d=(u>0)*1.; r.append(sm(np.eye(S)-K*d[:,None]*G)); q.append(step)
                    if t in (1,64): z.append(sm(np.eye(S)-K*rng.permutation(d)[:,None]*G))
            R.append(r);Z.append(z);Q.append(q)
        f=lambda a:np.round(np.mean(a,0),3)
        print('K %.1f S %d t=%s\n   smin %s  min %.3f | independent D (t=1,64) %s | step %s'%(K,S,T,f(R),np.min(R),f(Z),f(Q)),flush=True)
