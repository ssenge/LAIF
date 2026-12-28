"""Tests the limiting plane (10) of PROOF.md along one solution with contraction rates of two further orders."""
import sympy as sp, numpy as np
from scipy.integrate import solve_ivp
x,y,z,w=X=sp.symbols('x y z w')
# expanding y (rate x^2), contracting z (rate x), contracting w (constant rate); couplings between all of them
p=-x**4/4+sp.Rational(3,2)*x**2*y**2-x*z**2/2-w**2/2+x**3*z+x**2*w/2
V=[sp.diff(p,s) for s in X]
def D(f): return [sum(sp.diff(c,s)*v for s,v in zip(X,V)) for c in f]
J=[list(X)]; 
for k in range(3): J.append([sp.expand(c) for c in D(J[-1])])
Jn=[sp.lambdify(X,sp.Matrix(j).jacobian(X),'numpy') for j in J]; jn=[sp.lambdify(X,j,'numpy') for j in J]
H=sp.lambdify(X,sp.hessian(p,X),'numpy'); f=sp.lambdify(X,V,'numpy')
s=solve_ivp(lambda t,u:np.array(f(*u)),[0,1e8],[.08,0,.01,.01],method='Radau',rtol=1e-11,atol=1e-16,dense_output=True)
gaps=[]
for t in (1e3,1e4,1e5,1e6,1e7,1e8):
    u=s.sol(t); ev,Q=np.linalg.eigh(np.array(H(*u),float)); o=np.argsort(-ev); ev,Q=ev[o],Q[:,o]
    lam=ev[0]; h=[lam,None,None]
    # groups by order of magnitude: {y,x}, {z}, {w}
    G=[Q[:,:2],Q[:,2:3],Q[:,3:4]]; h=[lam,-ev[2],-ev[3]]; B=[np.diag(ev[:2]/lam),-np.eye(1),-np.eye(1)]
    c=np.cumprod([1]+h); A=np.vstack([np.array(Jn[k](*u),float)/c[k] for k in range(4)])
    P=np.zeros((16,4)); col=0
    for i in range(3):
        for a in range(G[i].shape[1]):
            P[4*i:4*i+4,col]+=G[i][:,a]; P[4*i+4:4*i+8,col]+=G[i]@B[i][:,a]; col+=1
    q1,_=np.linalg.qr(A); q2,_=np.linalg.qr(P)
    gap=np.linalg.norm(q1-q2@(q2.T@q1),2); gaps.append(gap)
    print(f"t={t:.0e}  t*lambda={t*lam:.3f}  rates/lambda={h[1]/lam:.1f},{h[2]/lam:.1f}  distance to plane={gap:.4f}  |J1|/c1={np.linalg.norm(jn[1](*u))/c[1]:.4f}")
assert all(b<.5*a for a,b in zip(gaps,gaps[1:])) and gaps[-1]<1e-3
