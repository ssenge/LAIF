"""Chain r=(2,-1,-x), q=1, burdens 3 and 0.02 (lag 1), gains 1 (lag 2). Loss of the top predator as its extra mortality x grows."""
import numpy as np
from persistence_sim import run
xs=np.linspace(.2,.55,15); W=len(xs); r=np.stack([np.full(W,2.),np.full(W,-1.),-xs],1); q=np.ones((W,3))
K=np.zeros((W,3,3,3)); K[:,0,1,0]=-3; K[:,1,0,1]=1; K[:,1,2,0]=-.02; K[:,2,1,1]=1
h=np.tile(np.array([[1e-2,2,1e-2],[1e-2,1,1e-2],[1e-3]*3]),(W,1,1)); last={}
for name,ages in (('age 1',(1,0,0)),('ages 2 and 3',(0,.98,.02))):
    phi=np.zeros((W,3,3)); phi[:,:2]=ages; phi[:,2,0]=1
    _,lo,_,_=run(r,q,phi,K,20000,10000,h0=h); last[name]=xs[lo[:,2]>1e-13].max(); print(name,'top predator present up to x =',last[name].round(3))
assert last['age 1']<=.25<.4<last['ages 2 and 3']
