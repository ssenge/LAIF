"""ReLU student with opposite pairs against the absolute-value student: velocities agree up to the factor 1/4."""
import numpy as np
r=np.random.default_rng(0); d,k,n,N=6,3,5,4000
X=r.standard_normal((N,d)); y=r.standard_normal((n,d))*.4; bs=r.standard_normal(d); V=np.r_[np.ones(k),np.zeros(d-k)]
nm=lambda z:np.linalg.norm(z,axis=1)
X=np.r_[X,-X]                      # symmetric sample, so even and odd parts are orthogonal
def gabs(y):
    e=(nm(y)*abs(X@y.T)).sum(1)-abs(X[:,:k]).sum(1); P=X@y.T
    return np.array([(e[:,None]*(abs(P[:,[i]])*y[i]/nm(y)[i]+nm(y)[i]*np.sign(P[:,[i]])*X)).mean(0) for i in range(len(y))]),(e**2).mean()/2
def grelu(z,b):
    P=X@z.T; e=X@b+(nm(z)*np.maximum(P,0)).sum(1)-X@bs-np.maximum(X[:,:k],0).sum(1)
    return np.array([(e[:,None]*(np.maximum(P[:,[i]],0)*z[i]/nm(z)[i]+nm(z)[i]*(P[:,[i]]>0)*X)).mean(0) for i in range(len(z))]),(e[:,None]*X).mean(0),(e**2).mean()/2
z=np.r_[y,-y]/2**.5; g,gb,l=grelu(z,bs+V/2); G,L=gabs(y)
assert abs(l-L/4)<1e-12 and abs(gb).max()<1e-12 and abs(2**.5*g[:n]-G/4).max()<1e-12 and abs(g[:n]+g[n:]).max()<1e-12; print("ok")
