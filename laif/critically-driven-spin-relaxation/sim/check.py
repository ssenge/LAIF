"""Checks: identity for L^dag f(S_z); Z S^{2/3}->4.976; rms(S_z/S) S^{1/6}->sqrt(2/4.976); lam0(s)=lam0(1-s); KMS form of a bump."""
import numpy as np
from finite import J
from limit import lam0
from scipy.special import gamma
rng=np.random.default_rng(0)
for S in (3.,7.5):
    for w in (1.,1.3):
        m=np.arange(S,-S-.5,-1);a=np.sqrt(S*(S+1)-m[:-1]*(m[:-1]-1));Sm=np.diag(a,-1).astype(complex);n=len(m)
        A=Sm+1j*w*S*np.eye(n);H=A.conj().T;f=rng.normal(size=n);F=np.diag(f)
        lhs=(H@F@A-.5*(H@A@F+F@H@A))/S
        fe=np.r_[f,0.];fp=np.r_[0.,f][:n]             # order is decreasing m: f(m-1)=fe[i+1], f(m+1)=fp[i]
        d=fe[1:]-f;e=f-fp
        # boundary: d(-S) multiplies S^+S^-=0; e(S) uses f(S+1)=0 (any value works)
        rhs=(H@np.diag(e)@A+np.diag((S*(S+1)-m*m+m)*d-w*w*S*S*e))/(2*S)
        assert abs(lhs-rhs).max()<1e-10
print("identity ok")
c=np.sqrt(np.pi)/3*12**(1/6)*gamma(1/6);print("c",c,"rms const",np.sqrt(2/c))
for S in (100,400,1600):
    A,m=J(S);Ti=np.linalg.inv(A.toarray());s=(Ti**2).sum(1);Z=s.sum();p=s/Z
    out=[Z*S**(2/3),np.sqrt((p*m*m).sum())/S*S**(1/6)]
    if S<=400:
        h=np.exp(-(m/S**(2/3))**2);u,sv,_=np.linalg.svd(Ti);r=(u*sv)@u.T/np.sqrt(Z)
        B=A.toarray();F=np.diag(h);N=B.T@B;LF=(B.T@F@B-.5*(N@F+F@N))/S
        out+=[-np.trace(r@F@r@LF)/(np.trace(r@F@r@F)-(p*h).sum()**2)*S**(1/3)]
    print(S,np.round(out,4))
for s in (.6,.7,.8):print(s,lam0(s),lam0(1-s))
