"""Numerical search for the largest Dobrushin coefficient of k steps along a spine; asserts it is at most 3-2*sqrt(2) for k >= 5."""
import numpy as np, sys
rng=np.random.default_rng(1)
def M(r,t): return np.array([[0,r,r],[1,1-t,0],[0,t,0]],float)
def kernel(t,m):  # rows: parent state A,B,C ; cols child state; uses parent's t and child's message m
    K=M(1.0,t)*m[None,:]; s=K.sum(1,keepdims=True); s[s==0]=1; return K/s
def delta(P):
    rows=[P[i] for i in range(3) if P[i].sum()>0]
    if len(rows)<2: return 0.0
    return max(0.5*np.abs(x-y).sum() for x in rows for y in rows)
def dk(theta,k):
    # theta: t_0..t_{k-1} in (0,1) via sigmoid, s_1..s_{k-1} r=t+(1-t)*sig, z logs(3)
    theta=np.clip(theta,-25,25); sg=lambda x:1/(1+np.exp(-x))
    t=sg(theta[:k]); u=sg(theta[k:2*k-1]); z=np.exp(theta[2*k-1:2*k+2]); z/=z.sum()
    m=[None]*(k+1); m[k]=z
    for i in range(k-1,0,-1):
        r=t[i]+(1-t[i])*u[i-1]; m[i]=M(r,t[i])@m[i+1]; m[i]/=m[i].sum()
    P=np.eye(3)
    for i in range(k): P=P@kernel(t[i],m[i+1])
    return delta(P)
if __name__=="__main__":
    from scipy.optimize import minimize
    for k in range(2,9):
        best=0;arg=None
        for trial in range(60):
            th=rng.normal(0,6,2*k+2)
            res=minimize(lambda x:-dk(x,k),th,method='Nelder-Mead',options={'maxiter':800,'xatol':1e-6,'fatol':1e-9})
            if -res.fun>best: best=-res.fun;arg=res.x
        print(k,round(best,5)); sys.stdout.flush()
        if k>=5: assert best<=3-2*2**.5+1e-6
