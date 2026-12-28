"""NUMERICAL only (floating point, no part of any proof). Needs numpy and scipy.
numerics.py              short test
numerics.py search d n k largest variance of log rho_AB - log(1 x rho_B) over states with dim A = d, dim B = n, by gradient search from k starts
numerics.py grid D       classical B, dim A = D: for which angles t is a pair without labels optimal?"""
import sys, numpy as np
from scipy.optimize import minimize, brentq
def dd(f,df,l):
    a,b=np.meshgrid(l,l,indexing='ij'); g=abs(a-b)>1e-7*(a+b); s=np.where(g,a-b,1)
    return np.where(g,(f(a)-f(b))/s,df((a+b)/2))
def fun(y,dA,n):
    N=dA*n; X=(y[:N*N]+1j*y[N*N:]).reshape(N,N); s=(y@y); R=X@X.conj().T/s
    l,U=np.linalg.eigh(R); l=np.maximum(l,1e-14)
    RB=np.einsum('aiaj->ij',R.reshape(dA,n,dA,n)); m,W=np.linalg.eigh(RB); m=np.maximum(m,1e-14)
    I=np.eye(dA); H=lambda V,x:(V*x)@V.conj().T
    LB=H(W,np.log(m)); LT=np.kron(I,LB); L=H(U,np.log(l)); xl=H(U,l*np.log(l))
    m1=np.trace(xl).real-(m@np.log(m)); m2=l@np.log(l)**2-2*np.trace(xl@LT).real+m@np.log(m)**2
    G1=L-LT
    K=U@(dd(lambda x:x*np.log(x),lambda x:np.log(x)+1,l)*(U.conj().T@LT@U))@U.conj().T
    q=np.einsum('aiaj->ij',xl.reshape(dA,n,dA,n)); q=W@(dd(np.log,lambda x:1/x,m)*(W.conj().T@q@W))@W.conj().T
    G2=H(U,np.log(l)**2+2*np.log(l))-2*K+np.kron(I,-2*q+H(W,np.log(m)**2+2*np.log(m)))
    G=G2-2*m1*G1; G=G-np.eye(N)*np.trace(G@R).real
    g=2*G@X/s
    return -(m2-m1*m1),-np.concatenate([g.real.ravel(),g.imag.ravel()])
def search(dA,n,k,seed=0,it=3000):
    rng=np.random.default_rng(seed); out=[]
    for _ in range(k):
        N=dA*n; y=rng.normal(size=2*N*N)*np.tile(np.repeat(1,N)[None,:]*np.exp(-rng.uniform(0,2)*rng.random(N)*3),(2*N,1)).ravel()
        o=minimize(fun,y/np.linalg.norm(y),args=(dA,n),jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=2*it,ftol=1e-14,gtol=1e-9))
        N2=N*N; X=(o.x[:N2]+1j*o.x[N2:]).reshape(N,N); R=X@X.conj().T/(o.x@o.x)
        RB=np.einsum('aiaj->ij',R.reshape(dA,n,dA,n)); T=np.kron(np.eye(dA),RB)
        out.append((-o.fun,np.linalg.norm(R@T-T@R),np.linalg.eigvalsh(RB).round(4).tolist(),np.linalg.eigvalsh(R)[::-1][:5].round(4).tolist()))
    return sorted(out,key=lambda t:-t[0])
def setup(D):
    f=lambda a:(lambda s,c:-np.where(s>0,s*np.log(np.maximum(s,1e-300)/(D-1)),0)-c*np.log(c))(np.sin(a)**2,np.cos(a)**2)
    fp=lambda a:np.sin(2*a)*np.log((D-1)/np.tan(a)**2)
    return f,fp,np.arccos(1/np.sqrt(D))
def ab(D,t):
    f,fp,aD=setup(D); return brentq(lambda a:fp(a+t)-fp(a),1e-14,aD-t)
def gap(D,t,n=1500):
    f,fp,aD=setup(D); a=ab(D,t); b=a+t; g=fp(b)/(2*np.sin(t)); al=f(b)+g*np.cos(t); be=f(a)-g*np.cos(t)
    x=np.linspace(1e-9,aD,n); X,Y=np.meshgrid(x,x,indexing='ij')
    if al<np.log(D): return -9,0,aD,a,b,al
    if be>0: return -8,0,0,a,b,be
    G=(al-f(Y))*(f(X)-be)-(g*np.cos(Y-X))**2; k=np.unravel_index(G.argmin(),G.shape)
    return G[k]/g**2,x[k[0]],x[k[1]],a,b,al-np.log(D)
def corner(D,t):
    f,fp,aD=setup(D); a=ab(D,t); b=a+t; g=fp(b)/(2*np.sin(t)); L=np.log(D)
    return (f(b)+g*np.cos(t)-L)*(L-f(a)+g*np.cos(t))-g*g
if __name__ == "__main__":
    if sys.argv[1:2] == ["search"]:            # numerics.py search d n starts
        d, n, k = map(int, sys.argv[2:5]); r = search(d, n, k); print("d", d, "dim B", n, "largest variance found", r[0][0], "spectrum of rho_B", r[0][2])
    elif sys.argv[1:2] == ["grid"]:            # numerics.py grid D: is the one-spectrum pair optimal on a grid of angles?
        D = int(sys.argv[2]); aD = setup(D)[2]; m = min((gap(D, u * aD, 1200)[0], u) for u in np.linspace(.01, .99, 50)); print("D", D, "smallest gap %.2e at t = %.3f a_D" % m, "(negative: a second label helps)")
        bad = [u for u in np.linspace(.001, .999, 2000) if corner(D, u * aD) < 0]; print("a maximally mixed label helps for t/a_D up to", max(bad) if bad else None)
    else:
        x = np.random.default_rng(1).normal(size=32); g = fun(x, 2, 2)[1]; e = np.zeros(32); e[5] = 1e-5
        assert abs((fun(x + e, 2, 2)[0] - fun(x - e, 2, 2)[0]) / 2e-5 - g[5]) < 1e-6
        for d, n in ((2, 2), (2, 3), (3, 3)): print("d", d, "dim B", n, "largest variance found", search(d, n, 3)[0][0])
        for D in (4, 9, 49):
            f = setup(D)[0]
            for t in (.1, .5, 1.): assert abs(f(np.pi / 4 + t / 2) - f(np.pi / 4 - t / 2) - np.log(D - 1) * np.sin(t)) < 1e-12
        print("lower bound ln(d^2-1) sin t reproduced")
