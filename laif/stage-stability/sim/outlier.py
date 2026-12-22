"""Cycle with L stages, rate in row a of the life cycle matrix: R exp(-t Z_a), Z = xi/(K sqrt(L)) cut off at +-3 (bounded rates; small rate in rows with a high row sum), rho = 0, c = 1.
Rightmost eigenvalue of sampled communities between the rank-one threshold and the bulk threshold, against the root z of h(z) = 1; and with rates from an independent copy of the row sums."""
import numpy as np
rng=np.random.default_rng(3)
def D(Z,R,t):
    n,L=Z.shape; k=R*np.exp(-t*np.clip(Z,-3,3)); A=np.tile(-np.ones((L,L)),(n,1,1)); a=np.arange(L); A[:,a,a]-=k; A[:,a,(a+1)%L]+=k; return A      # rows sum to -q, q = L
from scipy.sparse.linalg import eigs
for L,R,t,sizes in ((5,60,1.,((120,12),(300,12),(600,8))),(8,60,.8,((75,8),(150,8)))):
    Z=rng.normal(size=(60000//L,L)); A=D(Z,R,t); I=np.eye(L)
    g=max((abs(np.linalg.inv(1j*w*I-A))**2).sum((1,2)).mean() for w in np.linspace(0,12,13)); G=np.linalg.inv(-A); e=(G.sum(1)*Z).sum(1).mean()/L; Kb=g**-.5; Ko=1/(np.sqrt(L)*e)
    def h(z,K): return K*np.sqrt(L)*(np.linalg.inv(z*I-A).sum(1)*Z).sum(1).mean()/L
    K=np.sqrt(Kb*Ko); a,b=0.,20.
    for _ in range(25): m=(a+b)/2; a,b=(m,b) if h(m,K)>1 else (a,m)
    print('L %d: K rank-one %.2f, K bulk %.2f; at K = %.2f predicted eigenvalue %.2f'%(L,Ko,Kb,K,a),flush=True)
    for S,n in sizes:
        v=[];u=[]
        for _ in range(n):
            X=rng.normal(size=(S,S,L,L))*K/S**.5; i=np.arange(S); X[i,i]=0
            for o,xi in ((v,X.sum((1,3))),(u,rng.normal(size=(S,L))*K*np.sqrt(L))):
                X[i,i]=D(xi/(K*np.sqrt(L)),R,t); J=X.transpose(0,2,1,3).reshape(S*L,S*L)
                o.append((6+1/eigs(np.linalg.inv(J-6*np.eye(S*L)),k=8,which='LM',return_eigenvectors=False,tol=1e-6)).real.max())
        f=lambda x:'%.2f +- %.2f'%(np.mean(x),np.std(x,ddof=1)/n**.5); print('  S = %d, %d samples: own row sums %s, independent copy %s'%(S,n,f(v),f(u)),flush=True)
