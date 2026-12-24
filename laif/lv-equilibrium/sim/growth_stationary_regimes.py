"""growth-stationary-regimes.md: the inequality in Lemma 1, Lemma 2 and formula (4.1) on random data."""
import numpy as np
rng=np.random.default_rng(3);n=40
for _ in range(500):
    z=np.abs(rng.normal(size=(n,6)))*rng.exponential(size=(n,1))          # E z_r z_s >= 0
    a=np.linalg.norm(z,axis=1);om=np.zeros((n+1,n))                        # om[t,r]: up in t, down in r
    inc=np.cumsum(rng.exponential(size=(n,n))[:,::-1],axis=1)[:,::-1]*(rng.random((n,1))<.7)
    for t in range(n):om[t+1]=om[t]+inc[t]*(np.arange(n)<=t)
    for t in range(n):
        lhs=(om[t+1]-om[t])@(z@z[t]);rhs=a[t]*((om[t+1]-om[t])@a);assert lhs<=rhs*(1+1e-12)
    g=np.sort(rng.exponential(size=n))[::-1];rho=np.sort(rng.random(n))[np.argsort(np.argsort(a))]
    assert g.sum()*(g*rho*a).sum()>=(g*rho).sum()*(g*a).sum()-1e-9
    ga,K,u,t,au,at,Gu,Gt=rng.random(8)+.01;q=1+ga;bu=au*(1-Gu)/(K*q);bt=at*(1-Gt)/(K*q);Nu=Gu*au*au/u
    phi=au*at-t*Nu-K*at*bu-K*ga*au*bt;Ru=au/u;Rt=at/t
    assert abs(phi/(au*at)-((Gu+ga*Gt)/q-Ru/Rt*Gu))<1e-9*(1+abs(phi/(au*at)))
print('ok')
