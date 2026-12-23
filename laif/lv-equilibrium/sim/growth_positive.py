"""Values of K_+ (without constraint (b)) and K_1 (with (b)) of growth-positive-correlation.md at rho = 0, in floating point.
Search over K from above in steps of 0.0025, each K with 31 values of s."""
import sys, numpy as np, cvxpy as cp
N,L=40,5.5
t,w=np.polynomial.legendre.leggauss(N//2)
z=np.concatenate([-(t+1)/2*L,(t+1)/2*L]); wz=np.concatenate([w,w])*L/2*np.exp(-z*z/2)/np.sqrt(2*np.pi)
Z,E=np.meshgrid(z,z,indexing='ij'); W=np.outer(wz,wz); W/=W.sum()
Z,E,sc=Z.ravel(),E.ravel(),np.sqrt(W.ravel()); Zp=np.maximum(Z,0)
q=cp.Variable(len(sc)); lo_=cp.Parameter(len(sc)); a_=cp.Parameter(len(sc)); s_=cp.Parameter(); c_=cp.Parameter()   # q = p*sqrt(weight)
psi=a_@q
PR=cp.Problem(cp.Minimize(psi),[q>=lo_,cp.norm(q)<=1,(sc*Zp)@q==s_,psi>=0,(sc*Z)@q>=c_])
def ok(K,s,g,b):
    lo_.value=K*Zp*sc; a_.value=sc*(s*Z+np.sqrt(max(1-s*s,0))*E)/np.sqrt(2); s_.value=s/np.sqrt(2); c_.value=1/(2*K) if b else -9.
    try: PR.solve(solver=cp.CLARABEL,max_threads=1)
    except cp.SolverError: return False
    return PR.status in('optimal','optimal_inaccurate') and s/np.sqrt(2)-K*(.5+g*psi.value)>=-1e-6
def top(g,b,hi,floor):
    """largest K <= hi, on a grid of step 0.0025, that is feasible for some s (feasibility is not monotone in K for fixed s, so search from above)"""
    S=np.linspace(.70,.9999,31); K=hi
    while K>floor:
        for s in S:
            if ok(K,s,g,b): return K,s
        K-=.0025
    return floor,1.
for g in map(float,sys.argv[1:]):
    kc=np.sqrt(2)/(1+g); kp,_=top(g,0,1.18 if g<.35 else 1.135,kc); k1,s=top(g,1,kp+.0025,kc)
    print(f'{g} K_c {kc:.4f} K_1 {k1:.4f} (s={s:.3f}) K_+ {kp:.4f}, both + at most 0.0025 on this s grid',flush=True)
