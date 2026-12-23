"""End points of training with the learned skip for the two teachers of Theorem 1.
A run counts as ending at the certified minimum if, after merging its rows onto the nearest line of the centre,
all angles and all entries differ from the centre by less than 1e-3. Exact fit: loss below 1e-9 times E f*^2."""
import inspect
import numpy as np, skip_experiment as S
exec(inspect.getsource(S.run).replace('def run(','def run_rows(').replace('return loss(P[0],P[1],T)','return P[0],P[1],loss(P[0],P[1],T)'),S.__dict__)
N=200
for e,f in ((.01,'split_center.txt'),(.015,'center.txt')):
    t=np.array([[0,0,1],[1,-1,1],[-1,2,3],[2,1,0],[-2*e,e,0]],float); T=np.repeat(t[None],N,0); v=S.self_energy(T[:1])[0]; c=np.loadtxt(f); cu=c/np.linalg.norm(c,axis=1)[:,None]
    for m,steps in ((5,20000),(5,100000),(8,20000),(8,100000)):
        W,b,l=S.run_rows(T,np.random.default_rng(30000+m).normal(size=(N,m,3)),'skip',steps); hit=0
        for U in W:
            d=U@cu.T; a=np.abs(d).argmax(1); M=np.array([(U[a==j]*np.sign(d[a==j,j])[:,None]).sum(0) for j in range(len(c))])
            ang=max(np.sqrt(max(0,1-(d[r,a[r]]/np.linalg.norm(U[r]))**2)) for r in range(m)); hit+=max(np.abs(M-c).max(),ang)<1e-3
        fit=int((l/v<1e-9).sum()); print(f'e={e} width {m}, {steps} steps: at the minimum {hit}, exact fit {fit}, other {N-hit-fit} of {N}; median loss {np.median(l):.3e}, median loss / E f*^2 {np.median(l/v):.1e}',flush=True)
