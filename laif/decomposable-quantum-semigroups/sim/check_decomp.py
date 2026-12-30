"""Numerical checks for PROOF.md (support only, not part of any proof)."""
import numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(1)
def basis(n):
    for i in range(n):
        for j in range(n):
            E=np.zeros((n,n),complex);E[i,j]=1;yield i,j,E
def mat(f,n):   # superoperator, row-major vec
    return np.array([f(E).reshape(-1) for _,_,E in basis(n)]).T
def app(S,X): return (S@X.reshape(-1)).reshape(X.shape)
def choi(S,n,co=False):
    C=np.zeros((n*n,n*n),complex)
    for i,j,E in basis(n): C+=np.kron(E.T if co else E,app(S,E))
    return C
mine=lambda C:np.linalg.eigvalsh((C+C.conj().T)/2)[0]
def split(l,k,t):
    a,b=expm(t*(l+k)),expm(t*(l-k)); return (a+b)/2,(a-b)/2
# 1. Lemma 1 in M_2: ||psi(1)|| <= 5 delta (delta on a grid of the sphere, 1% slack)
th,ph=np.meshgrid(np.linspace(0,np.pi,61),np.linspace(0,2*np.pi,121))
A=np.stack([np.cos(th/2)+0j,np.exp(1j*ph)*np.sin(th/2)],-1).reshape(-1,2)
Bp=np.stack([-A[:,1].conj(),A[:,0].conj()],-1)
def ratio(vs):  # psi(X)=sum v* X^T v ; psi(aa*) = sum |v* conj(a)><.|
    d=sum(abs(np.einsum('ni,ij,nj->n',A,v,Bp))**2 for v in vs).max()
    return np.linalg.eigvalsh(sum(v.conj().T@v for v in vs))[-1]/d
r=0
for _ in range(3000):
    vs=[rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)) for _ in range(rng.integers(1,4))]
    if rng.random()<.5: vs=[v+v.T for v in vs]
    r=max(r,ratio(vs))
ext=ratio([np.array([[2,0],[0,0]],complex),np.array([[0,1],[1,0]],complex)])
print("lemma: max random ratio %.3f, extremal example %.4f (bound 5)"%(r,ext)); assert r<5.05 and abs(ext-5)<.01
# 2. sharp example L(X)=tr X - X on M_2
L=mat(lambda X:np.trace(X)*np.eye(2)-X,2)
k=mat(lambda X:np.array([[4*X[0,0]+X[1,1],X[0,1]],[X[1,0],X[0,0]]]),2)
for name,M,nrm in(("nonunital",L,1),("unital",L-np.eye(4),2)):
    for t in(1e-1,1e-2,1e-4):
        p,q=split(M-k,k,t); assert mine(choi(p,2))>-1e-12 and mine(choi(q,2,True))>-1e-12
        print(name,t,"||psi_t||/(t||L||)=%.4f"%(np.linalg.norm(app(q,np.eye(2)),2)/(t*nrm)))
# 3. fibre generators L_x on M_4 of the C*-algebra example
P1=np.diag([1,1,0,0]).astype(complex);P2=np.eye(4)-P1
def fibre(x):
    h=np.exp(-1/x**2) if x else 0.; V=np.diag([1,h])
    def c(X):
        Y=X[:2,:2]; Z=np.zeros((4,4),complex); Z[2:,2:]=V@(Y if x>=0 else Y.T)@V; return Z
    G=lambda X:np.trace(X@P1)*P1+np.trace(X@P2)*(P1+P2)
    g=(c(np.eye(4))+G(np.eye(4)))/2
    k=mat(c,4) if x<0 else np.zeros((16,16),complex)
    l=mat(lambda X:G(X)-g@X-X@g,4)+(mat(c,4)-k)
    return l,k
for x in(-1,-.5,-.2,0,.2,.5,1):
    l,k=fibre(x)
    assert np.allclose(app(l+k,np.eye(4)),0)
    for t in(.1,1.):
        p,q=split(l,k,t); assert np.allclose(p+q,expm(t*(l+k)))
        a,b=mine(choi(p,4)),mine(choi(q,4,True)); assert a>0 and b>-1e-12
        print("x=%5.2f t=%.1f minChoi(phi)=%.2e (interior), minChoi^G(psi)=%.1e"%(x,t,a,b))
# 4. curve example: jump of the coCP part, eventually decomposable example
S=lambda t:expm(t*np.array([[-1,3.],[0,-1]]))
print("Bloch norms",[round(np.linalg.norm(S(t),2),4) for t in(.05,.5,1,2,3,5)])
