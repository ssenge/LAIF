"""Nonlinear model with atomic ages on a grid: b + log form solved with Lambert W.  Convergence for every r (extinctions included), box invariance, cycles outside."""
import numpy as np
from scipy.special import lambertw
rng=np.random.default_rng(2)
def rho(X): return max(abs(np.linalg.eigvals(X)))
def sat(q,C,r):
    b=np.zeros(len(q))
    for _ in range(20000): b=np.maximum(0,(r+C@b)/q)
    return b
def run(q,P,M,r,phi,kp,km,b0,steps):
    """phi[i]: (ages,weights); kp,km[i][j]: (delays,weights). b0: history (L,n)."""
    n=len(q); L=len(b0); b=np.vstack([b0,np.zeros((steps,n))])
    for t in range(L,L+steps):
        for i in range(n):
            a,w=phi[i]; lam=r[i]
            for j in range(n):
                if P[i,j]: d,u=kp[i][j]; lam+=P[i,j]*(u@b[t-d,j])
                if M[i,j]: d,u=km[i][j]; lam-=M[i,j]*(u@b[t-d,j])
            lb=np.log(q[i])+np.log(w@b[t-a,i]+1e-300)+lam
            b[t,i]=lambertw(np.exp(lb)).real/q[i] if lb<500 else np.inf
    return b
def ker(L,m=2):
    k=rng.integers(1,m+1); return rng.integers(1,L+1,k),rng.dirichlet(np.ones(k))
ext=0; mx=0; slow=0
for trial in range(60):
    n=rng.integers(1,5); q=rng.uniform(.5,2,n); C=rng.normal(size=(n,n)); C*=rng.uniform(.3,.9)/rho(abs(C)/q[:,None])
    P=np.maximum(C,0);M=np.maximum(-C,0)
    if trial%2: r=rng.normal(size=n)*1.5
    else: r=np.diag(q)@(bs0:=rng.uniform(.3,2,n))-C@bs0
    bs=sat(q,C,r); ext+=(bs<1e-12).any(); L=12
    phi=[ker(L) for _ in range(n)]; K=lambda:[[ker(L) for _ in range(n)] for _ in range(n)]
    b=run(q,P,M,r,phi,K(),K(),np.exp(rng.normal(size=(L,n))),3000)
    # box: weights d with (diag q-|C|) d>0
    d=np.linalg.solve(np.diag(q)-abs(C),np.ones(n)); assert (d>0).all()
    V=(abs(b-bs)/d).max(1); W=np.array([V[t-L:t].max() for t in range(L,len(V)+1)])
    assert (np.diff(W)<=1e-9*(1+W[:-1])).all()          # sup over the history never increases
    slow+=V[-L:].max()>1e-3; mx=max(mx,V[-L:].max())
print("inside: 60 webs, with extinctions:",ext,"largest final deviation",mx,"not yet within 1e-3:",slow); assert mx<.05
# outside: predator-prey, semelparous, common generation 10, harm by half-grown predators
for ratio in (.9,.98,1.05,1.2,1.5):
    q=np.array([1.,1.]); g=ratio; P=np.array([[0,0],[g,0]]); M=np.array([[0,g],[0,0]]); bs=np.array([1.,1.]); r=q*bs-(P-M)@bs
    f=[(np.array([10]),np.ones(1))]*2; kp=[[(np.array([10]),np.ones(1))]*2]*2; km=[[(np.array([5]),np.ones(1))]*2]*2
    b=run(q,P,M,r,f,kp,km,1+.01*rng.normal(size=(10,2)),6000); amp=np.ptp(b[-100:],0); print("ratio",ratio,"final range prey, predator",amp.round(4))
    assert (amp.max()<1e-3)==(ratio<1)
