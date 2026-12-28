"""Best escape route, one-neuron survival probability, backward in time. theta general.
Modes: g (many efficient spikes, no killing, everybody lifted to theta), b (few efficient spikes, killing), increment +1 between b steps."""
import numpy as np, sys
from scipy.linalg import expm
rng=np.random.default_rng(0)
def ops(k,l,th,dt):
    n=2*(th+1); ix=lambda i,f:2*i+f
    B=np.zeros((n,n))
    for i in range(th+1):
        B[ix(i,1),ix(i,0)]+=l; B[ix(i,1),ix(i,1)]-=l
    B[ix(th,1),ix(th,1)]-=k                       # efficient spike kills
    B[ix(th,0),ix(0,1)]+=k; B[ix(th,0),ix(th,0)]-=k
    I=np.zeros((n,n))
    for i in range(th+1):
        for f in (0,1): I[ix(i,f),ix(min(i+1,th),f)]=1
    G=np.zeros((n,n))
    g=expm(dt*np.array([[-k,k],[l,-l]]))
    for i in range(th+1):
        for f in (0,1): G[ix(i,f),ix(th,0)]=g[f,0]; G[ix(i,f),ix(th,1)]=g[f,1]
    return expm(dt*B),I,G
def best(k,l,th,dt=0.1,n=80,it=4000):
    B,I,G=ops(k,l,th,dt); p=k/(k+l); q=1-p
    M=[B,I@B,I@I@B,G]; N=2*(th+1)
    fin=np.ones(N); fin[2*th+1]=q
    st=np.zeros(N); st[2*th]=q; st[2*th+1]=p
    top=(0,None)
    for r in range(4):
        s=rng.choice(4,n,p=[[.7,.1,.05,.15],[.25]*4,[.1,.1,.1,.7],[.9,.05,.0,.05]][r])
        def val(s):
            v=fin
            for a in s[::-1]: v=M[a]@v
            return st@v
        c=val(s)
        for _ in range(it):
            t=s.copy(); i=rng.integers(n); j=min(n,i+rng.integers(1,12)); 
            if rng.random()<.5: t[i:j]=rng.integers(4)
            else: t[i]=rng.integers(4)
            d=val(t)
            if d>=c: s,c=t,d
        if c>top[0]: top=(c,''.join('bijg'[a] for a in s))
    return 1-p*p,top
for th in (1,2,3):
    for k in (.2,1,5): 
        b,(c,s)=best(k,1.,th); print(th,k,'1-p^2=%.6f best=%.6f'%(b,c),s,flush=True)
