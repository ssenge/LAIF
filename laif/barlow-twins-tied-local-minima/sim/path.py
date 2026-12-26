# numerical check of Theorem 4: build the ansatz, solve C(Om)=Lam+t^2 I by Gauss-Newton, report the distance to the start
import numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(0)
def run(lam,Vb,name):
    M=np.diag(lam); D,K=Vb.shape; Q=np.linalg.qr(np.c_[Vb,rng.standard_normal((D,D-K))])[0]; Q[:,:K]=Vb
    B=Q.T@M@Q; Lm=np.diag(B)[:K].copy(); G=B[K:,:K]; H=B[K:,K:]
    assert np.abs(B[:K,:K]-np.diag(Lm)).max()<1e-10
    Y=np.zeros((D-K,K))
    for mu in np.unique(Lm.round(8)):
        J=np.where(abs(Lm-mu)<1e-6)[0]; o=np.setdiff1d(range(K),J)
        T=H-mu*np.eye(D-K)-G[:,o]@np.diag(1/(Lm[o]-mu))@G[:,o].T
        u,s,vt=np.linalg.svd(G[:,J]); g=int((s>1e-8).sum()); N=vt[g:].T; F=u[:,g:]
        if N.shape[1]==0: continue
        e,f=np.linalg.eigh(F.T@T@F); n=N.shape[1]; assert (e[-n:]>1e-9).all(),'inertia'
        Y[:,J]+=F@f[:,-n:]@np.diag(e[-n:]**-.5)@N.T
    A=np.zeros((K,K)); S=G.T@Y+Y.T@G
    for i in range(K):
        for j in range(K):
            if abs(Lm[i]-Lm[j])>1e-6: A[i,j]=-S[i,j]/(Lm[i]-Lm[j])
    iu=np.triu_indices(K); sk=np.triu_indices(K,1); ns=len(sk[0])
    def Om(x):
        O=np.zeros((D,D)); a=np.zeros((K,K)); a[sk]=x[:ns]; O[:K,:K]=a-a.T; y=x[ns:].reshape(D-K,K); O[K:,:K]=y; O[:K,K:]=-y.T; return O
    C=lambda x:(expm(-Om(x))@B@expm(Om(x)))[:K,:K]
    for t in (.1,.03,.01):
        x=t*np.r_[A[sk],Y.ravel()]; tgt=np.diag(Lm+t*t)
        r=lambda x:(C(x)-tgt)[iu]
        for _ in range(60):
            R=r(x)
            if abs(R).max()<1e-13: break
            J=np.array([(r(x+1e-6*e)-r(x-1e-6*e))/2e-6 for e in np.eye(len(x))]).T
            x=x-np.linalg.lstsq(J,R,rcond=1e-7)[0]
        print(name,'t',t,'residual %.1e'%abs(r(x)).max(),'|V(t)-V0|/t %.3f'%(np.linalg.norm(expm(Om(x))[:,:K]-np.eye(D)[:,:K])/t))
E4=np.eye
# (i) span(v2,v3), D=3; (ii) tie block of two eigenvectors in a rotated basis; (iii) tie mixing an eigenvector and a non-eigenvector
run([3,2,1.],np.eye(3)[:,1:],'inv')
O=np.linalg.qr(rng.standard_normal((2,2)))[0]
run([5,4,2,2,1.],np.eye(5)[:,2:4]@O,'tie-eig')
u=np.zeros(6); u[1]=u[5]=2**-.5   # eigenvalues 4 and 0: Rayleigh quotient 2
run([5,4,3,2,1,0.],np.c_[np.eye(6)[:,3],u]@O,'tie-mixed')
run([5,4,3,2,1,0.],np.c_[np.c_[np.eye(6)[:,3],u]@O,np.eye(6)[:,4]],'3 columns')
