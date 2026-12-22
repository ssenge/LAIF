"""Finite size at small rates: Delta = 0.05, rho = 0, c = 1, rates from the row sums. Rightmost real part at 0.85, 1.2, 1.4 K_c, mean and standard error."""
import os,sys,numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rule import bulk,root
from scipy.sparse.linalg import eigs
rng=np.random.default_rng(1); De,q=.05,2; kb=root(lambda K:bulk(K,De,0,1)); print('K_c %.3f'%kb)
for S,n in ((120,20),(400,6),(1000,3)):
    for f in (.85,1.2,1.4):
        v=[]
        for _ in range(n):
            X=rng.normal(size=(S,S,2,2))*f*kb/S**.5; i=np.arange(S); X[i,i]=0; xi=X.sum((1,3)); p=np.maximum(0,q-xi[:,0])+De; g=np.maximum(0,q-xi[:,1])+De
            X[i,i]=np.stack([np.stack([-1-p,p-1],-1),np.stack([g-1,-1-g],-1)],1)
            v.append(eigs(X.transpose(0,2,1,3).reshape(2*S,2*S),k=1,which='LR',ncv=60,maxiter=3000,return_eigenvectors=False,tol=1e-3).real.max())
        print('S %d, %.2f K_c: %.2f +- %.2f (%d samples)'%(S,f,np.mean(v),np.std(v,ddof=1)/n**.5,n),flush=True)
