"""Theorem 1(b), steps 1-4: log-determinant of random J-z against the Dyson formula, and U_0 > U^0 above the threshold. Determinants only, no spectra. L = 3 and 2, general covariance."""
import numpy as np
rng=np.random.default_rng(5)
def run(L,S,z,f):
    B=np.linalg.qr(rng.normal(size=(L*L,L*L)))[0]*np.sqrt(rng.uniform(.3,1.7,L*L)); b=B.T.reshape(-1,L,L)      # X_ij = K/sqrt(S) sum_v b_v g_v
    D=[]
    while len(D)<4:
        d=rng.normal(size=(L,L)); d-=np.eye(L)*(np.linalg.eigvals(d).real.max()+rng.uniform(.6,1.2)); D.append(d)
    D=np.array(D); A=D-z*np.eye(L); G=np.linalg.inv(A); H=lambda M:np.swapaxes(M.conj(),-1,-2)
    s1=lambda P:sum(x@P@x.T for x in b); s2=lambda P:sum(x.T@P@x for x in b)
    T=np.array([np.mean(G@s1(E.reshape(L,L))@H(G),0).ravel() for E in np.eye(L*L)]).T
    K=f/np.sqrt(max(abs(np.linalg.eigvals(T)))); I=np.eye(L)
    def U(K,eta=1e-5):
        u=v=I*.5+0j
        for _ in range(6000):
            P=eta*I+K*K*s1(v); Q=eta*I+K*K*s2(u)
            un=np.linalg.inv(P+A@np.linalg.inv(Q)@H(A)).mean(0); vn=np.linalg.inv(Q+H(A)@np.linalg.inv(P)@A).mean(0)
            e=abs(un-u).max()+abs(vn-v).max(); u=.5*(u+un); v=.5*(v+vn)
            if e<1e-13: break
        P=eta*I+K*K*s1(v); Q=eta*I+K*K*s2(u)
        F=np.mean([np.linalg.slogdet(np.block([[P,a],[-H(a),Q]]))[1] for a in A])
        return (F-np.trace(u@(K*K*s1(v))).real)/(2*L), np.trace(u@s1(v)).real/(2*L)
    U0=np.mean([np.linalg.slogdet(a)[1] for a in A])/L; val,der=U(K); h=1e-4; num=(U(K+h)[0]-U(K-h)[0])/(4*K*h)
    X=np.einsum('ijv,vab->iajb',rng.normal(size=(S,S,L*L)),b)*K/np.sqrt(S); 
    for i in range(S): X[i,:,i,:]=0
    J=X.reshape(L*S,L*S).astype(complex)
    for i in range(S): J[L*i:L*i+L,L*i:L*i+L]=A[i%4]
    return U0,val,np.linalg.slogdet(J)[1]/(L*S),der,num
print('L  z  K/K(z) | U^0  U_0(Dyson)  sampled (1/n)log|det| | dU/dK^2 formula, numeric')
for L,S in ((2,400),(3,280)):
    for z in (.1,.2+.5j):
        for f in (.8,1.3,1.8):
            U0,v,h,d,m=run(L,S,z,f); print(L,z,f,'| %.4f %.4f %.4f | %.4f %.4f'%(U0,v,h,d,m),flush=True)
            assert abs(v-h)<.02 and abs(d-m)<2e-3 and (v>U0+1e-3 if f>1 else abs(v-U0)<1e-3)
