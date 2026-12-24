"""Mortality acting on all ages, including classes that go on to exert pressure (Theorem E), unit time steps."""
import numpy as np
from scipy.special import lambertw
def run_depletion(rng,trials=40,L=10,steps=2500):
    done=0; mx=0; rat=[]
    while done<trials:
        n=rng.integers(1,4); m=n                                # environment k = pressure of species k
        q=rng.uniform(.5,2,n); c=rng.uniform(0,1,(n,L))*(rng.random((n,L))<.5); c[:,-1]+=.1   # exerted by ages 1..L
        phi=rng.dirichlet(np.full(L,.3),n)                      # reproduction ages 1..L
        dl=rng.uniform(0,1,(n,m,L))*rng.uniform(0,.12); f=rng.uniform(0,1,(n,m))*rng.uniform(0,.25)*(1-np.eye(n)); bs=rng.uniform(.3,1.5,n)
        # n_j(t,a)=b_j(t-a)exp(-sum_{h=1..a} sum_k dl[j,k,h-1]E_k(t-a+h-1)), E_k=sum_a c[k,a-1] n_k ; fertility gain f_ik E_k
        cum=np.cumsum(dl,2)                                     # n,m,L
        E=c.sum(1)*bs
        for _ in range(500): E=np.array([(c[k]*bs[k]*np.exp(-np.einsum('m,ma->a',E,cum[k]))).sum() for k in range(n)])
        gam=np.diag(c.sum(1)); Z=np.array([[ (c[k]*bs[k]*cum[k,l]).sum() for l in range(m)] for k in range(n)])
        if max(abs(np.linalg.eigvals(Z)))>=1: continue
        G=(cum[:,:,-1]+f)@np.linalg.solve(np.eye(m)-Z,gam)
        R=max(abs(np.linalg.eigvals(G/q[:,None])))
        if not .3<R<.97: continue
        rat.append(R); eq=np.log((phi*np.exp(-np.einsum('m,ima->ia',E,cum))).sum(1))+f@E; r=q*bs-eq
        N=np.zeros((n,L+1)); N[:,1:]=bs[:,None]*np.exp(rng.normal(size=(n,L))); 
        for t in range(steps):
            # N[:,a] is density at age a now (already reduced)
            En=(c*N[:,1:]).sum(1); B=(phi*N[:,1:]).sum(1)*np.exp(r+f@En); b=lambertw(q*B).real/q
            # move to the next time: survivors suffer pressure En during the step from age a to a+1
            new=np.zeros_like(N); new[:,1]=b*np.exp(-(dl[:,:,0]@En)); new[:,2:]=N[:,1:-1]*np.exp(-np.einsum('m,ima->ia',En,dl[:,:,1:])); N=new
        mx=max(mx,abs(b-bs).max()); done+=1
    print("depletion: 40 webs with the criterion of Theorem E, rho between",min(rat),max(rat),"largest final deviation",mx); assert mx<1e-3
