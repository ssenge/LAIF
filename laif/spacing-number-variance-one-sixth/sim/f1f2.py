"""Monte Carlo tests on the raw densities: (5.0) for COE_4, F2 for COE_4 -> CSE_2, moments of the perturbed lattice."""
import numpy as np
from scipy.integrate import quad
def S(p,q,a,f): return quad(lambda y:f(p*y)*f(q*y),0,a)[0]
def rhs(n,a,z):
    H=np.arange(n//2)+.5; d=[np.linalg.det(np.eye(n//2)+(z*z-1)*2/np.pi*np.array([[S(p,q,a,f) for q in H] for p in H])) for f in (np.cos,np.sin)]
    return (d[0]+z*d[1])/(1+z)
rng=np.random.default_rng(2); x=rng.uniform(-np.pi,np.pi,(2_000_000,4)); w=np.ones(len(x))
for i in range(4):
    for j in range(i): w*=abs(np.exp(1j*x[:,i])-np.exp(1j*x[:,j]))
for a,z in ((.8,.3),(2.,.5),(1.3,2.)):
    m=w*z**(abs(x)<a).sum(1); e=m.sum()/w.sum(); se=np.std(m-e*w)/w.mean()/len(x)**.5
    r=rhs(4,a,z); print(a,z,"MC",round(e,5),"+-",round(se,5),"formula",round(r,5)); assert abs(e-r)<4.5*se
y=np.sort(x,1); d=y[:,2]-y[:,0]                       # alternate pair of COE_4 against density |2 sin(d/2)|^4 on (0,2pi)
for k in (1,2):
    g=lambda u:abs(2*np.sin(u/2))**4; ex=quad(lambda u:np.cos(k*u)*g(u),0,2*np.pi)[0]/quad(g,0,2*np.pi)[0]
    c=np.cos(k*d); e=(w*c).sum()/w.sum(); se=np.std(w*(c-e))/w.mean()/len(x)**.5; print("F2 k",k,round(e,5),"+-",round(se,5),round(ex,5)); assert abs(e-ex)<4.5*se
q=rng.uniform(0,1,10**6); b=(rng.uniform(size=10**6)<q)*1-(rng.uniform(size=10**6)<q)*1
print("perturbed lattice m2,m4",(b**2).mean(),(b**4).mean())
