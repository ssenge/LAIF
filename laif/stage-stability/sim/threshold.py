"""Rightmost eigenvalue of random two- and three-stage communities (n = 240) at 0.8 K_c and 1.25 K_c."""
import numpy as np
rng=np.random.default_rng(11)
def tm(z,D,r):
    L=D.shape[1]; g=np.linalg.inv(z*np.eye(L)-D); o=np.ones((L,L))
    f=lambda P:np.mean(g@((1-r)*np.trace(P)*np.eye(L)+r*P.sum()*o)@np.swapaxes(g.conj(),1,2),0).ravel()
    return max(abs(np.linalg.eigvals(np.array([f(E.reshape(L,L)) for E in np.eye(L*L)]).T)))
def cycle(L,c,k): return -(1-c)*np.eye(L)-c*np.ones((L,L))+np.diag(k)@(np.roll(np.eye(L),1,1)-np.eye(L))
for L,c,r,k in ((2,1,0,.4),(2,1,0,2),(2,1,.4,2),(2,.3,-.2,1),(3,1,0,1),(3,1,0,8),(3,.5,.3,3),(3,0,-.1,4)):
    S=240//L; D=np.array([cycle(L,c,k*np.exp(rng.normal(0,.4,L))) for _ in range(S)])
    Kc=max(tm(1j*y,D,r) for y in np.linspace(0,3*k+3,60))**-.5; out=[]
    C=np.linalg.cholesky((1-r)*np.eye(L*L)+r*np.ones((L*L,L*L)))
    for f in (.8,1.25):
        X=(rng.normal(size=(S,S,L*L))@C.T).reshape(S,S,L,L)*f*Kc/S**.5
        X[np.arange(S),np.arange(S)]=D; out.append(np.linalg.eigvals(X.transpose(0,2,1,3).reshape(S*L,S*L)).real.max())
    print('L=%d c=%.1f rho=%.1f k=%.1f  K_c=%.3f  rightmost real part %.3f / %.3f'%(L,c,r,k,Kc,*out),flush=True); assert out[0]<0<out[1]
