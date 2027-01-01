"""Corollary (single diamond): with heavy ratios h_1 < ... < h_k a certificate exists iff
sum_{i>=2} beta_i / min_{j<i} beta_j < 1.  Compared with the linear program of certE.py."""
import os,sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from major import Net
from certE import certificate
rng=np.random.default_rng(5); cnt=[0,0]; skip=0
for it in range(600):
    k=int(rng.integers(2,5)); tail=np.array([-1]+[0]*k+[1]); head=np.array([0]+[1]*k+[2]); m=k+2
    w=np.exp(rng.uniform(-3.5,0,k)); be=np.ones(m); be[0]=0; be[1:k+1]=w/w.sum()
    g=np.exp(rng.uniform(-1,3,m)); v=np.exp(rng.uniform(-1,1.5,m)); ww=np.exp(rng.uniform(-1,1,m)); xb=rng.uniform(2,10,m)
    N0=Net(tail,head,be,g,v,ww,xb,0.0); fe1=be.copy(); fe1[0]=1
    d=rng.uniform(.5,.97)*(N0.cap/fe1).min(); N=Net(tail,head,be,g,v,ww,xb,d)
    h=(N.dem(N.xbar-N.fe/N.w)/N.fe)[1:k+1]; b=be[1:k+1][np.argsort(h)]
    val=sum(b[i]/b[:i].min() for i in range(1,k))
    if abs(val-1)<1e-3: skip+=1; continue
    got=certificate(N) is not None; assert got==(val<1),(val,got); cnt[got]+=1
print("criterion agrees with the LP on",sum(cnt),"diamonds; certificate:",cnt[1],"none:",cnt[0],"skipped",skip)
