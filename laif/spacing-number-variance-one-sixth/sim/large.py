"""Larger L for V-v and kappa_4 (window |s-L|<=9), identity (5.2), and a circular-ensemble test of F1/F2."""
import numpy as np, check as c
from scipy.integrate import simpson
c.gx,c.gw=np.polynomial.legendre.leggauss(150)
for L in range(-3,9):
    for n in range(-9,20): assert abs(L-n)==abs(-(-L//2)+(-n//2))+abs(L//2-n//2)
h=.05; u=np.arange(-9,9+h/2,h); k=np.arange(65)
for L in (12,20,30,40):
    r=[]
    for i in (0,1,2):
        P=[c.dists(L+x)[i] for x in u]; n=np.arange(len(P[0]))
        D=np.array([p@abs(L-n)-abs(x) for p,x in zip(P,u)])
        ks=c.cums([0]+[j*(j-1)/2*simpson(u**(j-2)*D,x=u) for j in (2,3,4)]); q=P[len(u)//2]
        kn=c.cums([q@(n-L)**j for j in (1,2,3,4)]); r.append((kn[0]-ks[0],kn[1]+ks[1],kn[2]-ks[2]))
    print(L,*[np.round(x,5) for x in r],"beta4: L*(V-v-1/6)=",round(L*(r[2][0]-1/6),5))
# COE from CUE: U^T U, N=60; counts in windows of length s=2.6 mean spacings
rng=np.random.default_rng(1); N=60; s=2.6; cnt=np.zeros(9); tot=0
for _ in range(3000):
    q,rr=np.linalg.qr(rng.normal(size=(N,N))+1j*rng.normal(size=(N,N))); q=q*(np.diag(rr)/abs(np.diag(rr)))
    e=np.sort(np.angle(np.linalg.eigvals(q.T@q))%(2*np.pi))*N/(2*np.pi)
    for a in np.arange(0,N,3.):
        m=int((((e-a)%N)<s).sum()); cnt[m]+=1; tot+=1
print("COE N=60 pmf",np.round(cnt[:6]/tot,4)); print("kernel    pmf",np.round(c.dists(s)[0][:6],4))
