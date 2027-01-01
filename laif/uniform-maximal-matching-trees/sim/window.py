"""Numerical search: sup of the max cross ratio of products of w spine matrices N(sig,rho)=[[0,1,0],[1,sig,rho],[1,sig,0]]
with sig >= 1-rho (regular), optionally with a free first vertex (sig>=0, rho in [0,1] arbitrary)."""
import numpy as np, itertools, sys
rng=np.random.default_rng(1)
def N(s,r): return np.array([[0,1,0],[1,s,r],[1,s,0]],float)
def cr(P):
    R=[i for i in range(3) if P[i].sum()>0]; C=[k for k in range(3) if P[:,k].sum()>0]
    best=1.0
    for i,j in itertools.permutations(R,2):
        for k,l in itertools.permutations(C,2):
            if P[i,l]*P[j,k]==0: return np.inf
            best=max(best,P[i,k]*P[j,l]/(P[i,l]*P[j,k]))
    return best
def sample(free):
    r=rng.random()**rng.choice([1,8]); r=1-r if rng.random()<.5 else r
    e=rng.random()**rng.choice([1,8,30])*rng.choice([1,10,1e3])
    return ((e if free else (1-r)+e), r)
def sup(w,free_first,trials=40000):
    best=0;arg=None
    for _ in range(trials):
        ps=[sample(free_first and i==0) for i in range(w)]
        P=np.eye(3)
        for s,r in ps: P=P@N(s,r)
        c=cr(P)
        if c>best: best,arg=c,ps
    return best,arg
if __name__=='__main__':
    # bare path (sig=0,rho=1): N0^5 has cross ratio exactly 2
    N0=N(0,1); assert abs(cr(np.linalg.matrix_power(N0,5))-2)<1e-12 and cr(np.linalg.matrix_power(N0,4))==np.inf
    for w in [3,4,5,6]:
        for ff in [False,True]:
            b,a=sup(w,ff,20000); print(w,'free-first' if ff else 'regular',round(b,6),[(round(s,3),round(r,3)) for s,r in a]); sys.stdout.flush()
