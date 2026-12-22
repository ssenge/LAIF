"""Theorem 2(i),(ii) for L stages: matrix formula against the full map T_z, maximum at z = 0, upper bound q/sqrt(1+(L^2-1)rho)."""
import numpy as np
rng=np.random.default_rng(3)
for t in range(150):
    L=int(rng.integers(2,6)); c=rng.uniform(0,1); q=1+(L-1)*c; neg=t%3==0; r=rng.uniform(-1/(L*L-1),0) if neg else rng.uniform(0,1); o=np.ones(L); D=[]
    for _ in range(3):
        M=np.exp(rng.normal(0,1.5,(L,L)))*(rng.random((L,L))<.7); np.fill_diagonal(M,0); np.fill_diagonal(M,-q-M.sum(1)); D.append(M)      # off-diagonal >= 0, rows sum to -q
    def rad(z):
        G=np.linalg.inv(z*np.eye(L)-np.array(D)); f=lambda P:np.mean([g@((1-r)*np.trace(P)*np.eye(L)+r*P.sum()*np.ones((L,L)))@g.conj().T for g in G],0).ravel()
        return max(abs(np.linalg.eigvals(np.array([f(E.reshape(L,L)) for E in np.eye(L*L)]).T)))
    G=np.linalg.inv(-np.array(D)); g=(G**2).sum((1,2)).mean(); w=(G.sum(1)**2).sum(1).mean(); r0=rad(0)
    assert abs(max(abs(np.linalg.eigvals([[(1-r)*g,(1-r)*L/q**2],[r*w,r*L*L/q**2]])))/r0-1)<1e-8
    assert r0**-.5<=q/np.sqrt(1+(L*L-1)*r)*(1+1e-9)
    if not neg: assert max(rad(1j*y) for y in np.linspace(.05,8,30))<=r0*(1+1e-9)
print('150 random life cycles, 2 to 5 stages: formula, upper bound and (rho >= 0) maximum at 0 hold')
# sharpness of the upper bound: cycle at equal rates k
for L in (2,3,5):
    for c in (0,1):
        for r in (-.9/(L*L-1),0,.5):
            q=1+(L-1)*c; o=np.ones((L,L)); K=[]
            for k in (10,1000):
                D=-(1-c)*np.eye(L)-c*o+k*(np.roll(np.eye(L),1,0)-np.eye(L))
                def rad(z):
                    g=np.linalg.inv(z*np.eye(L)-D); f=lambda P:(g@((1-r)*np.trace(P)*np.eye(L)+r*P.sum()*o)@g.conj().T).ravel()
                    return max(abs(np.linalg.eigvals(np.array([f(E.reshape(L,L)) for E in np.eye(L*L)]).T)))
                K.append(max(rad(1j*y) for y in np.r_[np.linspace(0,10,41),np.linspace(.1,1.5,60)*k])**-.5*np.sqrt(1+(L*L-1)*r)/q)
            assert K[0]<=1+1e-9 and .99<K[1]<=1+1e-9, (L,c,r,K)
print('equal-rate cycles approach the upper bound')
