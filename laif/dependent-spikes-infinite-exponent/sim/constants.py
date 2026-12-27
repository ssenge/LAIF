import numpy as np
# E T^2 for lambda~N(0,1), nu=|lambda|xi (claim 1/8); delta_cos(t) = -t^2 exp(-t^2)/2; skew-law moments; C_2=ET^2/2, C_1=0, skew C_1=C_2=0
x,w=np.polynomial.hermite_e.hermegauss(80); w=w/w.sum()
Y=2**.5*x; T=np.array([((Y0/2+x/2**.5)**2-1)@w for Y0 in Y])/2; print('E T^2',T**2@w)
L,G=np.meshgrid(x,x); Wt=np.outer(w,w)
for t in (.5,1,2): print('delta',t,(Wt*np.cos(t*(L+G))*(L*L-1)).sum()/2,-t*t*np.exp(-t*t)/2)
tau=np.array([2,-.5]);p=np.array([.2,.8]); print('tau moments',[float(p@tau**k) for k in (1,2,3)])
# lognormal law, log|lambda|=2G, nu=sin(pi G): E|lambda|^k nu = e^{2k^2} E sin(pi(G+2k)) = 0; first-order signal mu_cos(t)
g=np.linspace(-14,18,2000001); h=g[1]-g[0]
for t in (.5,1,1.5,2): print('mu_cos',t,(np.exp(-g*g/2-t*t/2)*np.cos(t*np.exp(2*g))*np.sin(np.pi*g)).sum()*h/(2*np.pi)**.5/1.5**.5)
for k in range(5): print('E|l|^k nu',k,(np.exp(2*k*g-g*g/2)*np.sin(np.pi*g)).sum()*h/(2*np.pi)**.5)
# coefficient bound of Theorem 3 for the example: C_k=E c_k(y)^2 by quadrature
from math import factorial
He=lambda k,z:np.polynomial.hermite_e.hermeval(z,[0]*k+[1])/factorial(k)**.5
for k in range(1,9):
    c=np.array([sum(wi*(He(k,(abs(li)*1.+x)/2**.5)@w+He(k,(-abs(li)+x)/2**.5)@w)/2 for li,wi in zip(Y0/2+x/2**.5,w)) for Y0 in Y]); print('C',k,round(float(c**2@w),6))
