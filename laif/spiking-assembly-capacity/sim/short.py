"""Short presentations without any normalization: overlaps, recall, completion."""
import numpy as np
def run(n,k,p,beta,T,m,seed):
    r=np.random.default_rng(seed); W=(r.random((n,n),dtype=np.float32)<p).astype(np.float32); np.fill_diagonal(W,0); sets=[]; St=[]; load=np.zeros(n,int)
    for a in range(m):
        s=(r.random((k,n),dtype=np.float32)<p).sum(0).astype(np.float32); s0=s.copy(); A=None
        for t in range(T):
            F=s+(0 if A is None else W[A].sum(0)); B=np.lexsort((r.random(n),-F))[:k]
            s[B]*=1+beta
            if A is not None: W[np.ix_(A,B)]*=1+beta
            A=B
        sets.append(np.sort(A)); St.append(s); load[A]+=1
        if a+1 in (n//k,2*n//k,4*n//k,8*n//k,16*n//k):
            M=np.zeros((a+1,n),np.float32)
            for b,x in enumerate(sets): M[b,x]=1
            O=M@M.T/k; np.fill_diagonal(O,0); idx=r.choice(a+1,min(a+1,60),replace=False); rec=[];comp=[]
            for b in idx:
                B=None
                for _ in range(3): B=np.argsort(-(St[b]+(0 if B is None else W[B].sum(0))),kind='stable')[:k]
                rec.append(len(np.intersect1d(B,sets[b]))/k)
                B=r.permutation(sets[b])[:k//2]
                for _ in range(3): B=np.argsort(-W[B].sum(0),kind='stable')[:k]
                comp.append(len(np.intersect1d(B,sets[b]))/k)
            print(f'n={n} k={k} beta={beta} T={T} m={a+1} = {(a+1)*k/n:.0f} n/k, overlap max {O.max():.2f} mean {O.sum()/max(1,a*(a+1)):.3f} load max {load.max()} recall {np.mean(rec):.2f} min {min(rec):.2f} completion {np.mean(comp):.2f} min {min(comp):.2f}',flush=True)
# After a collapse a few weights can overflow (float32); the rows before the collapse are not affected.
for n, k, b in ((2000, 60, .15), (4000, 60, .15), (8000, 60, .15), (12000, 60, .15)): run(n, k, .5, b, 5, 16*n//k, 5)
