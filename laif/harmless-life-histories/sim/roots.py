"""Follow the limit root x0+2 pi i to Erlang life cycles with k classes per period; return the first k=2^m with Re z>0."""
import numpy as np
from scipy.optimize import brentq
def rho(X): return max(abs(np.linalg.eigvals(X)))
def first_k(e,Cp,T,D,kmax=2**22):
    """v_i=e_i(phi_i*v_i+sum_j Cp_ij k_ij*v_j), ages T_i, delays D_ij; phases at 2 pi make every term nonnegative."""
    n=len(e); h=lambda z,t,k: np.exp(-k*t*np.log1p(z/k))
    N=lambda x: abs(e)[:,None]*(np.diag(np.exp(-x*T))+abs(Cp)*np.exp(-x*D))
    x0=brentq(lambda x:rho(N(x))-1,0,50)
    F=lambda z,k: np.linalg.det(np.eye(n)-e[:,None]*(np.diag(h(z,T,k))+Cp*h(z,D,k)))
    z=x0+2j*np.pi; good=None; k=kmax
    while k>=2:
        for _ in range(50):
            f=F(z,k); st=f*2e-6/(F(z+1e-6,k)-F(z-1e-6,k)); z-=st
            if abs(st)<1e-11: break
        if not(abs(F(z,k))<1e-7 and z.real>0): break
        good=k; k//=2
    return x0,good
