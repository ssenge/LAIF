"""Uninvadable equilibria x = (1 + K G x)_+ of random Lotka-Volterra communities. For each sample: iteration u -> 1 + K G u_+, then active-set Newton steps.
found: samples with an exact solution; phi: share of survivors (theory in brackets); smin: smallest singular value of I - K D G at the solution;
edge: rightmost eigenvalue of -I + K G on the survivors (theory -1 + K sqrt(phi)); lead: S times the rightmost eigenvalue of the linearization;
exp(rho): smallest |Psi(u) - Psi(u*)| / |u - u*| found at distance rho sqrt(S) by a search along weakest directions (0 would allow a second solution there); other: second solutions found from 6 random starts."""
import sys, numpy as np
from scipy.stats import norm
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 1)
def theory(K):
    if K*K>=2: return np.nan,np.nan
    v=1.
    for _ in range(200000): m=v**-.5; v=K*K*((1+v)*norm.cdf(m)+v**.5*norm.pdf(m))
    return v,norm.cdf(v**-.5)
def solve(M,u,it):
    S=len(u)
    for _ in range(it):
        u=1+M@np.maximum(u,0)
        if np.abs(u).max()>1e6: return None
    for _ in range(40):
        d=u>0; w=np.linalg.solve(np.eye(S)-M*d,np.ones(S))         # u = 1 + M D u
        if ((w>0)==d).all(): return w
        u=w
    return None
def expansion(M,us,rho):
    S=len(us); best=9.
    for s in (1,-1):
        D=(us>0)*1.
        for _ in range(4):
            v=np.linalg.svd(np.eye(S)-M*D)[2][-1]; u=us+s*rho*S**.5*v; dx=np.maximum(u,0)-np.maximum(us,0)
            best=min(best,np.linalg.norm(u-us-M@dx)/np.linalg.norm(u-us)); D=np.where(abs(u-us)>1e-12,dx/np.where(abs(u-us)>1e-12,u-us,1),D)
    return best
if __name__=='__main__':
    K=float(sys.argv[1]); v,ph=theory(K); print('K %.2f theory phi %.3f, mean square of x %.2f, edge %.3f'%(K,ph,v/K**2,-1+K*ph**.5))
    for S,n in eval(sys.argv[2]):
        R=[];other=0
        for _ in range(n):
            M=K*rng.normal(size=(S,S))/S**.5; u=solve(M,np.ones(S),300)
            if u is None: continue
            A=u>0; x=u[A]; B=M[np.ix_(A,A)]-np.eye(A.sum()); J=x[:,None]*B
            for _ in range(6):
                w=solve(M,1+rng.normal(size=S)*3*max(1,abs(u).std()),60); other+=(w is not None and np.abs(w-u).max()>1e-6)
            R.append([A.mean(),(x@x)/S,np.linalg.svd(np.eye(S)-M*A[:,None].T,compute_uv=False)[-1],np.linalg.eigvals(B).real.max(),S*max(np.linalg.eigvals(J).real.max(),u[~A].max())]+[expansion(M,u,r) for r in (.1,.5)])
        R=np.array(R)
        if len(R)==0: print('  S %4d: found 0/%d'%(S,n),flush=True); continue
        m=np.median(R,0); print('  S %4d: found %d/%d phi %.3f x2 %.2f smin med %.3f min %.4f edge med %.3f max %.3f lead max %.2g exp(.1) med %.3f min %.4f exp(.5) med %.3f min %.4f other %d'%(S,len(R),n,m[0],m[1],m[2],R[:,2].min(),m[3],R[:,3].max(),R[:,4].max(),m[5],R[:,5].min(),m[6],R[:,6].min(),other),flush=True)
