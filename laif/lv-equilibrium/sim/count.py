"""All uninvadable equilibria of small communities by enumeration of the supports: share of samples by number of equilibria, sum of the signs of det(I - K G_II), mean number."""
import sys, numpy as np
from collections import Counter
rng=np.random.default_rng(4)
def allsol(M):
    S=len(M); out=[]
    masks=(np.arange(1,2**S)[:,None]>>np.arange(S))&1
    for A in np.array_split(masks,max(1,len(masks)//2048)):
        W=np.eye(S)-M*A[:,None,:]                       # u = 1 + M D u
        dt=np.linalg.det(W); u=np.linalg.solve(W,np.ones((len(A),S,1)))[:,:,0]
        ok=((u>0)==(A==1)).all(1); out+=list(np.sign(dt[ok]))
    return out
for K in (.6,1.,1.2,1.35,1.6):
    for S,n in ((4,4000),(8,1500),(12,60)):
        c=Counter(); sg=Counter(); t=0
        for _ in range(n):
            o=allsol(K*rng.normal(size=(S,S))/S**.5); c[len(o)]+=1; sg[int(sum(o))]+=1; t+=len(o)
        print('K %.2f S %2d: number'%(K,S),dict(sorted((k,round(v/n,3)) for k,v in c.items())),' sum of signs',dict(sorted((k,round(v/n,3)) for k,v in sg.items())),' mean %.3f'%(t/n),flush=True)
