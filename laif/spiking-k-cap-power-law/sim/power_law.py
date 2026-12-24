"""k-cap without plasticity on Chung-Lu graphs with power-law weights: where does the cap end?"""
import numpy as np
def run(n,k,tau,avg,seed,T=40):
    r=np.random.default_rng(seed); w=(np.arange(1,n+1)/n)**(-1/(tau-1)); w*=avg/w.mean(); W=w.sum()
    G=np.zeros((n,n),bool)
    for i in range(n):
        q=np.minimum(1,w[i]*w[i+1:]/W); G[i,i+1:]=r.random(n-i-1)<q
    G|=G.T; deg=G.sum(0); top=set(np.argsort(-deg,kind='stable')[:k].tolist())
    A=r.choice(n,k,replace=False); seen={}; out=[]
    for t in range(T):
        F=G[A].sum(0); A=np.lexsort((r.permutation(n) if t<0 else np.arange(n)[::-1],-F))[:k]   # fixed order, low-degree vertices first in ties
        out.append((len(top&set(A.tolist()))/k, float(np.median(A))/k)); key=tuple(sorted(A.tolist()))
        if key in seen: break
        seen[key]=t
    F=G[A].sum(0); th=np.sort(F)[-k]
    print(f'tau={tau} n={n} k={k} avg={avg} seed={seed} steps={t+1} period={t-seen.get(key,t)} share of top-k degrees by step {[round(x[0],2) for x in out[:6]]} end {out[-1][0]:.2f} median rank/k {out[-1][1]:.2f} threshold/k {th/k:.2f} ties at threshold {int((F==th).sum())} pmax {min(1,w[0]*w[0]/W):.2f} p_kk {min(1,w[k-1]**2/W):.2f}',flush=True)
for tau in (2.3,2.7,3.5,5.):
    for n,k in ((4000,40),(12000,40),(12000,200)):
        for s in (1,2): run(n,k,tau,20.,s)
