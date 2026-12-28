"""Jacobians of the finite free convolution, score vectors, and the l^p norm of J=(A,B) on mean-zero pairs."""
import numpy as np
from math import factorial as F
def conv(a,b,n):
    # coefficient lists, a[k] = coeff of x^(n-k), bilinear extension of [+]_n
    return np.array([sum(F(n-i)*F(n-j)/(F(n)*F(n-i-j))*a[i]*b[j] for i in range(n+1) for j in [k-i] if 0<=j<=n) for k in range(n+1)])
def score(a):
    d=a[:,None]-a[None,:]; np.fill_diagonal(d,np.inf); return (1/d).sum(1)
def jac(al,be):
    n=len(al); p=np.poly(al); q=np.poly(be); r=conv(p,q,n); g=np.sort(np.roots(r).real); dr=np.polyder(r)
    A=np.empty((n,n)); B=np.empty((n,n))
    for j in range(n):
        pj=np.r_[0,np.poly(np.delete(al,j))]; qj=np.r_[0,np.poly(np.delete(be,j))]
        A[:,j]=np.polyval(conv(pj,q,n),g)/np.polyval(dr,g); B[:,j]=np.polyval(conv(p,qj,n),g)/np.polyval(dr,g)
    return g,A,B
def cen(phi,q):
    # argmin_c ||phi-c||_q by bisection on sum |phi-c|^(q-1) sgn
    lo,hi=phi.min(),phi.max()
    for _ in range(60):
        c=(lo+hi)/2; d=phi-c
        if (np.abs(d)**(q-1)*np.sign(d)).sum()>0: lo=c
        else: hi=c
    return phi-(lo+hi)/2
def opnorm(A,B,p,rng,starts=6,it=60,init=()):
    """lower bound (power iteration) for sup ||Au+Bv||_p^p/(||u||_p^p+||v||_p^p), u,v mean zero"""
    n=len(A); q=p/(p-1); best=(0,None)
    L=list(init)+[(rng.standard_normal(n)**3,rng.standard_normal(n)**3) for _ in range(starts)]
    for u,v in L:
        u=u-u.mean(); v=v-v.mean()
        for _ in range(it):
            w=A@u+B@v; w/=np.abs(w).max()
            phi=np.abs(w)**(p-1)*np.sign(w)
            a=cen(A.T@phi,q); b=cen(B.T@phi,q)
            u=np.abs(a)**(q-1)*np.sign(a); v=np.abs(b)**(q-1)*np.sign(b)
        R=(np.abs(A@u+B@v)**p).sum()/((np.abs(u)**p).sum()+(np.abs(v)**p).sum())
        if R>best[0]: best=(R,(u,v))
    return best
def deficit(al,be,p):
    g=np.sort(np.roots(conv(np.poly(al),np.poly(be),len(al))).real)
    f=lambda a:(np.abs(score(a))**p).sum()**(-1/(p-1))
    return f(g)/(f(al)+f(be))
if __name__=="__main__":
    rng=np.random.default_rng(1)
    al,be=np.sort(rng.normal(size=5)),np.sort(rng.normal(size=5)); g,A,B=jac(al,be)
    assert np.allclose(A@score(al),score(g)) and np.allclose(B@score(be),score(g)) and np.allclose(A.sum(0),1) and A.min()>-1e-9
    print("selfcheck ok")
    import time; t=time.time()
    for n in (3,4,5):
      for p in (1.1,1.5,1.9):
        m=(0,)
        for k in range(25):
            al=np.sort(rng.normal(size=n)**3); be=np.sort(rng.normal(size=n)**3)*np.exp(rng.normal())
            _,A,B=jac(al,be); R,x=opnorm(A,B,p,rng,3,25)
            if R>m[0]: m=(R,al,be,x)
        print(n,p,m[0],flush=True)
    print(time.time()-t)
