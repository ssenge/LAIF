"""Theorem F(ii): partial sums of l*(c_l + 1/(beta pi^2 l^2)) for L up to 30, compared with the stated constants."""
import numpy as np, check as c
from scipy.integrate import simpson
c.gx,c.gw=np.polynomial.legendre.leggauss(120)
h=.05; vs={1:[0],2:[0],4:[0]}
for L in range(1,31):
    u=np.arange(-min(L,8),8+h/2,h); P=[c.dists(max(L+x,1e-9)) for x in u]
    for i,b in enumerate((1,2,4)):
        n=np.arange(len(P[0][i])); vs[b].append(simpson([p[i]@abs(L-n)-abs(x) for p,x in zip(P,u)],x=u))
th={1:5/24-np.log(2*np.pi)/np.pi**2,2:1/12-np.log(2*np.pi)/2/np.pi**2,4:5/96-np.log(4*np.pi)/4/np.pi**2}
for b,v in vs.items():
    v=np.array(v); l=np.arange(1,30); cov=(v[2:]-2*v[1:-1]+v[:-2])/2; S=np.cumsum(l*(cov+1/(b*np.pi**2*l**2)))
    print(b,"partial sum",S[-1],"mean",S.mean(),"claimed",th[b])
    assert abs(S[-1]-th[b])<2e-4
