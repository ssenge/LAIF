"""Exact finite-S spectra at w: L=D[J]/S, J=S^-+iwS; gauge makes J real, transpose = weak symmetry."""
import numpy as np, scipy.sparse as sp, sys
from scipy.sparse.linalg import eigs, splu, LinearOperator
def J(S,w=1.):
    m=np.arange(S,-S-.5,-1); c=np.sqrt(S*(S+1)-m[:-1]*(m[:-1]-1)); n=len(m)
    return sp.csr_matrix(sp.diags([c,-w*S*np.ones(n)],[-1,0])),m
def low(S,w=1.,k=10):
    A,m=J(S,w);n=len(m);I=sp.identity(n);N=A.T@A
    L=(sp.kron(A,A)-.5*(sp.kron(N,I)+sp.kron(I,N)))/S
    out=[]
    i,j=np.triu_indices(n)
    for sg in (1,-1):
        a,b=(i,j) if sg==1 else (i[i<j],j[i<j]); d=len(a); r=np.arange(d); o=a!=b
        P=sp.csr_matrix((np.r_[np.ones(d),sg*np.ones(o.sum())],(np.r_[a*n+b,b[o]*n+a[o]],np.r_[r,r[o]])),shape=(n*n,d))
        M=(L[a*n+b]@P).tocsc()
        v=eigs(M,k=k,sigma=.013*S**(-1/3),return_eigenvectors=False)
        out.append(-v[np.argsort(-v.real)]*S**(1/3))
    return out
if __name__=="__main__":
    for S in map(float,sys.argv[1:]):
        e,o=low(S); print(S,"sym",np.round(e[:7],4),"\n   anti",np.round(o[:6],4),flush=True)
