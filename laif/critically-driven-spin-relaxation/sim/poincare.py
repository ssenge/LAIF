"""Checks for Theorem 6 (run at w>=1; delta<0 needs very large S): Hankel-Markov chain of omega_k, J^+J against JJ^+, and the best constant in
tr sigma|[J,X]|^2 >= c tr sigma X^2 over self-adjoint X with tr sigma X=0."""
import numpy as np
from scipy.linalg import eigvalsh, eigh
from finite import J
def omega(S,w=1.):
    k=np.arange(int(2*S)); q=(k+1)/(k+1.5)*((S+.5)**2-(k+1)**2/4)/(w*S)**2
    return q,np.r_[1,np.cumprod(q)]
def chain(S,w=1.):
    q,o=omega(S,w); n=len(o); h=np.r_[o[:-1]-o[1:],o[-1],np.zeros(n)]
    assert (h>=-1e-15).all(),(S,w)
    j=np.arange((o>1e-250).sum()); r=np.sqrt(o[j]) # shortcut: drops states of weight below 1e-250 (underflow at S=1000)
    B=h[np.minimum(j[:,None]+j,2*n-1)]/np.outer(r,r)
    e=eigvalsh(B); return e[-1],e[-2],e[0]
def comp(S,w=1.):
    A=J(S,w)[0].toarray(); a,b=A.T@A,A@A.T
    return eigvalsh(a,b)[-1],eigvalsh(b,a)[-1]
def best(S,w=1.):
    A=J(S,w)[0].toarray();n=len(A);T=np.linalg.inv(A);s=T@T.T;s/=np.trace(s);I=np.eye(n)
    # J=-iA' in the real gauge up to phase; [J,X]=c[A,X] with |c|=1. X = real symmetric + i real antisymmetric
    C=np.kron(A,I)-np.kron(I,A.T)                # vec row-major of AX-XA
    Q=C.T@np.kron(I,s)@C; N=np.kron(I,s)         # tr sigma M^T M = sum M_ij s_jk M_ik
    r=[]
    for sg in (1,-1):
        P=[]
        for i in range(n):
            for j in range(i,n):
                if sg==1 or i<j:
                    v=np.zeros((n,n));v[i,j]+=1;v[j,i]+=sg if i!=j else 0;P.append(v.ravel())
        P=np.array(P).T
        e=eigh(P.T@Q@P,P.T@N@P,eigvals_only=True); r.append(e[1] if sg==1 else e[0])
    return min(r)
if __name__=="__main__":
    print("S at w=1 where some q_k>1 (small S only):",[S/2 for S in range(1,60) if (omega(S/2)[0]>1).any()])
    for S in (5,10,30,100,300,1000): print(S,"chain",np.round(chain(S),4),"J+J vs JJ+",np.round(comp(S),3) if S<=300 else "",flush=True)
    for S in (1,2,3,5,8,10,12): print(S,"best c",round(best(S),4),"(upper bound 3+o(1) from X=S_x)")
    for w in (1.1,1.5,3.): print("w",w,[np.round(chain(S,w),3) for S in (10,40,80)],[np.round(comp(S,w),2) for S in (10,80)])
