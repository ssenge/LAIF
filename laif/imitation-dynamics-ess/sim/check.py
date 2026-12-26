# Checks: exact algebra (Fractions), averaged coefficient vs ODE, basin failure for ESS.
import numpy as np
from fractions import Fraction as F
from scipy.integrate import solve_ivp
# ---- exact algebra, n=4
p=[F(1,18)]*2+[F(8,18)]*2;e1=[24,24,-3,-3];e2=[16,-16,7,-7];e3=[7,-7,-2,2]
ip=lambda a,b:sum(w*x*y for w,x,y in zip(p,a,b));one=[1]*4
assert ip(one,one)==1 and ip(e1,e1)==ip(e2,e2)==72 and ip(e3,e3)==9
assert all(ip(a,b)==0 for a,b in [(one,e1),(one,e2),(one,e3),(e1,e2),(e1,e3),(e2,e3)])
re=[a*a-b*b for a,b in zip(e1,e2)];im=[2*a*b for a,b in zip(e1,e2)]
def sq(e,sgn):  # |<U^2, e1+sgn*i*e2>|^2 /144
    r=ip(re,e1)+sgn*ip(im,e2);i=ip(im,e1)-sgn*ip(re,e2);return (r*r+i*i)/144
vp,vm,v3=sq(None,1),sq(None,-1),(ip(re,e3)**2+ip(im,e3)**2)/9
assert (vp,vm,v3)==(29584,144,50176) and ip(re,re)+ip(im,im)==vp+vm+v3 and 2*(vp-vm)-v3==8704
def avg(b,w,nu,vp,vm,v3): return b*w*w/16*(vp-vm)-v3*w*w*(b*(w*w+nu*nu)+nu*(1+b*b*w*w))/(8*(nu*nu+4*w*w))
# ---- ODE in log coordinates
def run(A,p,f,L0,T,ts):
    def G(t,L):
        x=np.exp(L-L.max());x/=x.sum();g=f(A@x);return g-x@g
    s=solve_ivp(G,(0,T),L0,method='DOP853',rtol=1e-12,atol=1e-13,t_eval=ts);assert s.success
    X=np.exp(s.y-s.y.max(0));X/=X.sum(0);return (p[:,None]*np.log(p[:,None]/X)).sum(0)
def coef(A,p,f,f1,w,u0,N,name,pred,kap):
    P=2*np.pi/(w*f1);r=[]
    for k in kap:
        H=run(A,p,f,np.log(p*(1+k*u0)),40*P,P*np.array([20,40]))
        r.append(-(1/H[1]-1/H[0])/(20*P)/(4/N)**2/f1)   # H'=f1*c*(4H/N)^2
    print(name,'predicted',round(float(pred),5),'measured',np.round(r,5))
P4=np.array(p,float);E1,E2,E3=[np.array(e,float)/12 for e in (e1,e2,e3)] # |U|^2 mean 1
def K4(w,nu,eps=0):
    return 2*w*(np.outer(E1,E2)-np.outer(E2,E1))-16*nu*np.outer(E3,E3)-eps*(np.diag(1/P4)-1)
def eqdiag(K): c=-np.diag(K);return K+c-c@P4      # equal diagonal, payoff 0 at p
w,nu=1.,.05;c4=avg(1,w,nu,float(vp),float(vm),float(v3))/144**2
coef(K4(w,nu),P4,np.exp,1,w,E1,1,'n=4 exp     ',c4,(.08,.04,.02))
P3=np.array([.5,.25,.25]);K3=np.array([[0,1,-1],[-1,0,2],[1,-2,0.]]);u3=np.array([1.,-1,-1]);w3=2**-.5
g=lambda u:u+np.exp(u)
for lam in (0,4,12,20):
    coef(K3-lam*np.outer(np.ones(3),u3),P3,g,2,w3,u3,2,f'n=3 u+e^u lam={lam}',w3**2*(-.5/4+.25*lam/16),(.02,.01))
def basin(A,p,f,u0,T,name,amps):
    z=np.eye(len(p))-1/len(p);ev=np.sort(np.linalg.eigvalsh(z@(A+A.T)@z/2))[::-1]
    pay=A@p;assert np.ptp(pay)<1e-9
    print(name,'form eig',ev.round(5),'diag',np.diag(A).round(3))
    for k in amps:
        H=run(A,p,f,np.log(p)+k*u0,T,np.linspace(0,T,9));print('  amp',k,'H',np.array2string(H,precision=6))
basin(K4(w,nu,1e-5),P4,np.exp,E1,8000,'n=4 exp ESS',(.03,.5))
basin(eqdiag(K4(w,.01,1e-5)),P4,g,E1,8000,'n=4 u+e^u equal diagonal ESS',(.03,.5))
basin(K3-20*np.outer(np.ones(3),u3)-2e-5*(np.diag(1/P3)-1),P3,g,u3,8000,'n=3 u+e^u ESS',(.02,.1))
