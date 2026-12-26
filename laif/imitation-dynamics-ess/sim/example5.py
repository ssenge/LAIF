# Computed (not proved) robust examples, f=exp. Prints window means of H=KL(p|x), at two tolerances.
import numpy as np
from scipy.integrate import solve_ivp
def H(A,p,L,T,tol,win=6):
    def G(t,L):
        x=np.exp(L-L.max());x/=x.sum();w=np.exp(A@x);return w/(w@x)-1   # time rescaled by mean fitness
    s=solve_ivp(G,(0,T),L,method='DOP853',rtol=tol,atol=tol,t_eval=np.linspace(0,T,win*300));assert s.success
    X=np.exp(s.y-s.y.max(0));X/=X.sum(0);h=(p[:,None]*np.log(p[:,None]/X)).sum(0).reshape(win,-1)
    return h.mean(1).round(6),h[-1].min().round(6),h[-1].max().round(6),X[:,-300:].min().round(4)
r=[-1,10,20,-20,-10];A=np.array([[r[(j-i)%5] for j in range(5)] for i in range(5)])/5.;p=np.ones(5)/5
assert np.allclose(5*(A+A.T),-2*np.eye(5))
c=np.cos(2*np.pi*np.arange(5)/5)
for k in (.1,.5,1.5):
    for tol in (1e-8,1e-11): print('n=5 start',k,'tol',tol,*H(A,p,k*c,3000,tol))
# n=4, p=(1,1,8,8)/18, w=1, nu=.05, small definite part eps, and the equal-diagonal version
p=np.array([1,1,8,8])/18;e1,e2,e3=np.array([[24,24,-3,-3],[16,-16,7,-7],[7,-7,-2,2.]])
K=(np.outer(e1,e2)-np.outer(e2,e1))/72-.05*np.outer(e3,e3)/9-1e-5*(np.diag(1/p)-1)
B=K-np.outer(np.ones(4),np.diag(K));B=B-(B@p)[0]   # equal diagonal
for name,M in (('n=4',K),('n=4 equal diagonal',B)):
    print(name,'diag',np.diag(M).round(4))
    for k in (.03,.1,.2): print('  start',k,*H(M,p,np.log(p)+k*e1/12,9000,1e-10))
