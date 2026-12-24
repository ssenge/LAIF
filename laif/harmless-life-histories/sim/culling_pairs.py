"""Two pairs of species: (Ex5) small pulses lose and a finite pulse wins; (Ex6) a harmless pair in which rotation of year classes yields 13 % more. Also the instance of Corollary 2."""
import numpy as np
from scipy.optimize import minimize
def constbest(q,C,p,r):
    c=np.array([4.,4.]);h=4.
    for k in range(7):
        G=[np.linspace(max(0,c[i]-h),c[i]+h,201) for i in (0,1)];X=np.stack(np.meshgrid(*G,indexing='ij'),-1)
        S=X*np.exp(X*q-X@C.T-r);V=np.where((S<=X+1e-12).all(-1),(p*(X-S)).sum(-1),-9);c=X[np.unravel_index(V.argmax(),V.shape)];h/=10
    return c,V.max()
def pulse(q,C,p,r,b): # breeding age 2, gains lag 2, burdens lag 1
    Cp=C.clip(0);Cm=(-C).clip(0);s=b*np.exp(q*b-b@Cp.T+b[::-1]@Cm.T-r);return (p*(b-s)).sum()/2,(b-s).min(),s
def conds(q,C,p,r,x):
    E=np.exp(x*q-C@x-r);w=p*E;H=np.diag(q)-abs(C);A=np.diag(w)@H;N=A+A.T+H.T@np.diag(w*x)@H
    return E,np.linalg.eigvalsh(A+A.T)[0],np.linalg.eigvalsh(N)[0],np.linalg.eigvals(np.diag(1/x)+H).real.min() if (x>0).all() else -9
def best(q,C,p,r,x,amps=(.3,.9)):
    f=lambda y:(lambda t:-t[0]+100*max(0,-t[1]))(pulse(q,C,p,r,np.exp(y.reshape(2,2))))
    o=min((minimize(f,np.log(np.r_[x*(1+k),x*(1-k)]),method="Nelder-Mead",options=dict(maxiter=500)) for k in amps),key=lambda o:o.fun);return -o.fun,np.exp(o.x).reshape(2,2)
q=np.array([1.4,1.6]);C=np.array([[0,.33],[-1.94,0]]);p=np.array([1.,1.]);p=np.array([2.55,2.61]);r=np.array([4.66,5.67])
x,Y0=constbest(q,C,p,r);E,su,ne,k=conds(q,C,p,r,x);b=np.array([[2.6,2.57],[0.,.21]]);Y,mn,s=pulse(q,C,p,r,b)
print("Ex5 x*",x,"E",E,"Y*",Y0,"suff",su,"nec",ne,"K",k,"pulse",Y,"slack",mn,"s",s.tolist(),"harm",.33*1.94/(1.4*1.6))
assert ne>0 and k>0 and su<0 and mn>=0 and Y>Y0*1.01
# Ex6 harmless (m g = 0.72 < 1): two-year rotation of year classes = half the best constant yield of the web without burdens
q=np.array([1.,1.]);C=np.array([[0,1.2],[-.6,0]]);p=np.array([1.,3.]);r=np.array([4.,2.])
x,Y0=constbest(q,C,p,r);E,su,ne,k=conds(q,C,p,r,x);z,YP=constbest(q,C.clip(0),p,r)
Y,mn,s=pulse(q,C,p,r,np.array([z,[0.,0.]]))
print("Ex6 x*",x,"E",E,"Y*",Y0,"suff",su,"nec",ne,"rotation",Y,"half of web without burdens",YP/2,"cohort",z,"slack",mn)
assert abs(Y-YP/2)<1e-9 and mn>=0 and Y>1.12*Y0 and (x>0).all() and (E<1).all()
# Theorem 4 instance: obligate predator, harmless, weak growth
p=np.array([1.,4.]);H=np.array([[1,-.5],[-1,1.]]);M=np.array([[1,.5],[-1,1.]]);A=np.diag(p)@M;A=A+A.T;y=np.array([1.,.2]);rho=A@y/p
assert np.allclose(rho,[1.3,-.475]) and (rho-M@y>0).all() and np.linalg.eigvalsh(A)[0]>0 and np.linalg.eigvalsh(np.diag(p)@H+(np.diag(p)@H).T)[0]<0
print("Theorem 4 instance ok")
