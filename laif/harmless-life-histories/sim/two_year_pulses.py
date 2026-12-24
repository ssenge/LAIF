"""Two species, 1 gains P from 2, 2 is burdened M by 1. V = best two-year pulse; checks of upper bound, convexity, admissibility."""
import numpy as np
from scipy.optimize import minimize
def G(p,q,r,x,lam): return p*x*(1-np.exp(np.minimum(q*x-r-lam,50)))
def years(P,M,p,q,r,z):          # z = u1,v1,u2,v2; gains lag 2, burdens lag 1
    u1,v1,u2,v2=z
    return np.array([G(p[0],q[0],r[0],u1,P*u2),G(p[0],q[0],r[0],v1,P*v2),G(p[1],q[1],r[1],u2,-M*v1),G(p[1],q[1],r[1],v2,-M*u1)])
def shares(P,M,q,r,z):
    u1,v1,u2,v2=z; return np.exp([q[0]*u1-r[0]-P*u2,q[0]*v1-r[0]-P*v2,q[1]*u2-r[1]+M*v1,q[1]*v2-r[1]+M*u1])
def solve(P,M,p,q,r,n=161):
    X2=(max(r[1],0)+np.log(1+P*p[0]/q[0]/p[1])+.5)/q[1]; X1=(max(r[0]+P*X2,0)+.5)/q[0]
    a=np.linspace(0,X1,n); b=np.linspace(0,X2,n)
    A=G(p[0],q[0],r[0],a[:,None],P*b[None,:]); B=G(p[1],q[1],r[1],b[:,None],-M*a[None,:])
    R=np.full((n,n),-1e9); arg=np.zeros((n,n),int)
    for k in range(n):
        t=A[:,k][:,None]+B[k][None,:]; m=t>R; R[m]=t[m]; arg[m]=k
    f=lambda z:-years(P,M,p,q,r,np.abs(z)).sum()/2
    def pol(z,g):
        for _ in range(3): z=minimize(g,z,method="Nelder-Mead",options=dict(xatol=1e-9,fatol=1e-13,maxiter=3000)).x
        return np.abs(z),-g(z)
    i,j=np.unravel_index((R+R.T).argmax(),R.shape); i,j=max(i,j),min(i,j)
    zs,V=pol(np.array([a[i],a[j],b[arg[i,j]],b[arg[j,i]]]),f)
    k=R.diagonal().argmax(); g=lambda y:f(np.array([y[0],y[0],y[1],y[1]])); c,Y=pol(np.array([a[k],b[arg[k,k]]]),g)
    if Y>V: V=Y; zs=np.array([c[0],c[0],c[1],c[1]])
    return V,zs,Y,c,R
def N(P,M,p,q,r,c):
    E=np.exp([q[0]*c[0]-P*c[1]-r[0],q[1]*c[1]+M*c[0]-r[1]]); w=np.array(p)*E; H=np.array([[q[0],-P],[-M,q[1]]]); A=np.diag(w)@H
    return np.linalg.eigvalsh(A+A.T)[0],np.linalg.eigvalsh(A+A.T+H.T@np.diag(w*c)@H)[0],E
if __name__=="__main__":
    ex=dict(P=.33,M=1.94,p=(2.55,2.61),q=(1.4,1.6),r=(4.66,5.67))
    V,z,Y,c,_=solve(**ex); S=shares(ex["P"],ex["M"],ex["q"],ex["r"],z)
    print("culling.md pair: V",V,"pulse",z,"shares",S,"Y*",Y,"at",c,"D,N,E",N(**ex,c=c)); assert abs(Y-5.437)<2e-3 and V>=5.520
    # comparison: free b (period 2..6) and free spread kernels, unconstrained shares, must not exceed V
    rng=np.random.default_rng(0); worst=9
    for t in range(24):
        w=dict(P=rng.uniform(.1,1.5),M=rng.uniform(.1,2.5),p=tuple(rng.uniform(.3,4,2)),q=tuple(rng.uniform(.6,1.8,2)),r=tuple(rng.uniform(-.5,5,2))) if t else ex
        V,z,Y,c,_=solve(**w); L=int(rng.integers(2,7)); I=(np.arange(L)[:,None]-np.arange(L)[None,:])%L
        def f(v):
            b=v[:2*L].reshape(2,L)**2; k=np.exp(v[2*L:].reshape(2,L)); k/=k.sum(1,keepdims=True)
            return -(G(w["p"][0],w["q"][0],w["r"][0],b[0],w["P"]*k[0][I]@b[1])+G(w["p"][1],w["q"][1],w["r"][1],b[1],-w["M"]*k[1][I]@b[0])).mean()
        best=max(-minimize(f,np.r_[rng.uniform(0,1.8,2*L),rng.normal(size=2*L)*2],method="L-BFGS-B",options=dict(maxiter=300)).fun for _ in range(5))
        worst=min(worst,V-best); assert best<=V+1e-6*(1+V),(w,best,V)
        print(L,"V %.4f Y %.4f found %.4f"%(V,Y,best),"shares max",shares(w["P"],w["M"],w["q"],w["r"],z)[z>1e-6].max().round(3) if (z>1e-6).any() else None)
    print("ok, smallest V - found",worst)
