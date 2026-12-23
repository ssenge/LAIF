"""All incoming weights normalized after each stimulus: overlaps, loads, recall by the stimulus and completion from half, up to 3 n/k stimuli."""
import numpy as np, sys
def run(n,k,p,beta,T,m,seed):
    r=np.random.default_rng(seed); G=(r.random((n,n),dtype=np.float32)<p).astype(np.float64); np.fill_diagonal(G,0)
    S=(r.random((m,k,n),dtype=np.float32)<p).astype(np.float64); W=G.copy(); tot=G.sum(0)+S.sum((0,1)); sets=[]; load=np.zeros(n,int)
    for a in range(m):
        A=None; fired=np.zeros(n,int)
        for t in range(T):
            F=S[a].sum(0)+(0 if A is None else W[A].sum(0)); B=np.lexsort((r.random(n),-F))[:k]
            S[a][:,B]*=1+beta
            if A is not None: W[np.ix_(A,B)]*=1+beta
            stable=A is not None and set(A.tolist())==set(B.tolist()); A=B; fired[B]+=1
        c=tot/(W.sum(0)+S.sum((0,1))); W*=c; S*=c
        ov=[len(np.intersect1d(A,x))/k for x in sets]; sets.append(A); load[A]+=1
        if (a+1)*k*4//n!=(a)*k*4//n or a==m-1:
            rec=[len(np.intersect1d(np.argsort(-S[b].sum(0),kind='stable')[:k],sets[b]))/k for b in range(a+1)]
            comp=[len(np.intersect1d(np.argsort(-W[r.permutation(sets[b])[:k//2]].sum(0),kind='stable')[:k],sets[b]))/k for b in range(a+1)]
            print(f'n={n} k={k} T={T} m={a+1} m k/n={(a+1)*k/n:.2f} stable={stable} max overlap {max(ov) if ov else 0:.2f} load max {load.max()} unused {np.mean(load==0):.2f} recall mean {np.mean(rec):.2f} min {min(rec):.2f} completion mean {np.mean(comp):.2f} min {min(comp):.2f}',flush=True)
run(1500,75,.5,.3,60,60,1); run(1500,30,.5,.5,60,150,1); run(1500,75,.5,.3,12,60,1)
