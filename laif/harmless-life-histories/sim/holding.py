"""Holding a best cull (holding-the-cull.md): bounds of Theorem 1 with and without errors, the examples, Remark 1,
averages under fixed shares (Theorem 3 (ii), constants with all shares below 1,
and (i) for the best pulses of the examples) and the loss under errors in applying
the rule, without noise in births (Theorem 2). Numerical checks, not proofs."""
import numpy as np
from scipy.optimize import minimize, brentq
from scipy.special import lambertw
rng=np.random.default_rng(1)
def hinv(q,z): return lambertw(q*z).real/q          # h(b)=b e^{qb}=z
phi=lambda y: np.exp(y)-1-y

# A. random webs, timings, periodic targets, histories above and below the target, errors
def web():
    while True:
        n=rng.integers(1,5); A=int(rng.integers(1,5)); q=rng.uniform(.5,2,n)
        P=rng.uniform(0,1.2,(n,n))*(rng.random((n,n))<.4); M=rng.uniform(0,2,(n,n))*(rng.random((n,n))<.5)
        if n and max(abs(np.linalg.eigvals(P/q[:,None])))>.9: continue
        T=rng.integers(1,A+1,n); kp=rng.dirichlet(.4*np.ones(A),(n,n)); km=rng.dirichlet(.4*np.ones(A),(n,n))
        return n,A,q,P,M,T,kp,km
def Lval(b,t,P,M,kp,km,A):                          # b[t+A], lags 1..A
    w=b[t+A-1::-1][:A] if t+A-1>=0 else None
    return np.einsum('ij,ijs,sj->i',M,km,w)-np.einsum('ij,ijs,sj->i',P,kp,w)
def run(web_,r,y,b0,N,eps=0.,lam=None):
    n,A,q,P,M,T,kp,km=web_; b=np.zeros((N+A,n)); b[:A]=b0; s=np.zeros((N,n))
    for t in range(N):
        L=Lval(b,t,P,M,kp,km,A); a=rng.uniform(0,1,n); e1=eps*a*rng.choice([-1,1],n); e2=eps*(1-a)*rng.choice([-1,1],n)
        want=y[t+A]*np.exp(q*y[t+A]-r+L+e1); av=b[t+A-T,np.arange(n)]
        s[t]=np.minimum(av,want); b[t+A]=hinv(q,s[t]*np.exp(r-L+e2))
    return b,s
# B. pulses with gains at lag 2, burdens at lag 1, breeding age 2
def EE(x,q,r,P,M): return np.exp(q*x-r-x@P.T+x[::-1]@M.T)
def best(p,q,r,P,M,tries=60):
    n=len(q); f=lambda z:-.5*(p*z.reshape(2,n)*(1-EE(z.reshape(2,n),q,r,P,M))).sum(); B=None
    for _ in range(tries):
        o=minimize(f,rng.uniform(0,3,2*n)*rng.choice([1e-3,1,3],2*n),bounds=[(0,60)]*2*n,method='L-BFGS-B',options=dict(ftol=1e-15,gtol=1e-10))
        if B is None or o.fun<B.fun-1e-12:B=o
    x=B.x.reshape(2,n); x[x<1e-6]=0; return x,-B.fun
def radius(x,q,P,M):
    """multipliers of the pulse under the fixed shares E; absent classes are culled"""
    n=len(q); F=np.eye(2*n)                         # state (z(t-2), z(t-1)), z=log-perturbation
    for t in (0,1):
        X,Xo=x[t],x[1-t]; J=np.zeros((2*n,2*n)); J[:n,n:]=np.eye(n); d=1/(1+q*X)
        J[n:,:n]=np.diag(d)@(np.eye(n)+P*X[None]); J[n:,n:]=-np.diag(d)@(M*Xo[None])
        J[n:][X==0]=0; F=J@F
    return np.linalg.eigvals(F)
def sim(x,q,r,P,M,b0,N,shares=None):
    b=[np.array(b0[0],float),np.array(b0[1],float)]
    ys=[]
    for t in range(N):
        X=x[t%2]; L=M@b[-1]-P@b[-2]
        s=shares[t%2]*b[-2] if shares is not None else np.minimum(b[-2],X*np.exp(q*X-r+L))
        ys.append(b[-2]-s); b.append(hinv(q,s*np.exp(r-L)))
    return np.array(b[2:]),np.array(ys)
def report(name,p,q,r,P,M,x=None):
    pulse=x is None
    p,q,r,P,M=[np.array(a,float) for a in (p,q,r,P,M)]
    if x is None:x,V=best(p,q,r,P,M)
    x=np.array(x,float); E=EE(x,q,r,P,M); V=.5*(p*x*(1-E)).sum(); ev=radius(x,q,P,M); rad=max(abs(ev)); sh=np.where(x>0,E,0)
    print(name,"\n  x",x.round(5).tolist(),"V %.6f"%V,"E",sh.round(4).tolist(),"\n  multipliers over two years",np.round(ev,4),"radius %.4f"%rad)
    o,yo=sim(x,q,r,P,M,x*1.001,20000,sh); print("  fixed shares from 1.001x: average %.6f (years 10000-20000), last births"%((yo[10000:]@p).mean()),o[-4:].round(3).tolist())
    if pulse:                                       # Theorem 3 (i): fixed shares of a best pulse, random starts
        for _ in range(20): assert abs((sim(x,q,r,P,M,x*np.exp(rng.uniform(-3,1,x.shape)),6000,sh)[1][4000:]@p).mean()-V)<1e-4
    lam=-np.log(np.where(x>0,E,1e-300)); 
    for a in (.5,1e-2,1e-6):
        b,yy=sim(x,q,r,P,M,x*a,400); y=np.array([x[t%2] for t in range(400)])
        off=(abs(b-y)>1e-9).any(1); print("  rule from %g x: on target from year %d, average afterwards %.6f"%(a,off.nonzero()[0].max(initial=-1)+1,(yy[200:]@p).mean()))
        assert abs((yy[200:]@p).mean()-V)<1e-8
    return x,V,rad
if __name__=="__main__":
    worst=[0,0,0]; done=0
    while done<60:
        W=web(); n,A,q,P,M,T,kp,km=W; per=int(np.lcm.reduce(T))*int(rng.integers(1,3)); N=1500
        z=rng.uniform(.05,2,(per,n))
        for i in range(n):                              # some absent lineages
            if rng.random()<.4:
                c=rng.integers(T[i]); z[np.arange(per)%T[i]==c,i]=0
        y=np.array([z[(t-A)%per] for t in range(N+A)])
        need=np.array([y[t+A]*np.exp(q*y[t+A]+Lval(y,t,P,M,kp,km,A)) for t in range(per)]); av=np.array([y[t+A-T,np.arange(n)] for t in range(per)])
        R=np.where(av>0,need/np.where(av>0,av,1),0).max(0); lam0=rng.uniform(.05,1,n)
        r=np.log(np.where(R>0,R,1))+lam0                # smallest slack over the period = lam0 (r may be negative)
        b0=np.where(y[:A]>0,y[:A],1)*np.exp(rng.uniform(-9,1.5,(A,n)))*1.0
        G=1+(P+M)@(1/q)
        for eps in (0.,.5*min(lam0/(1+G))):
            b,s=run(W,r,y,b0,N,eps); mu=lam0-eps*(1+G)
            used=y[A:]>0
            if eps==0: assert (b[A:]<=y[A:]*(1+1e-9)).all()
            v=np.where(y>0,np.log(np.where(y>0,y,1)/np.where(b>0,b,1)),0.); u=y-b
            w=np.maximum(v-eps,0); zz=np.maximum(u-eps/q,0); ov=np.maximum(-u-eps/q,0)
            assert ov[A:].max()<1e-9
            C=np.array([w[A-T[i]:A,i].sum() for i in range(n)])+P@zz[:A].sum(0)+M@ov[:A].sum(0)
            U=np.linalg.solve(np.diag(q)-P,C); assert (zz[A:].sum(0)<=U+1e-6).all()
            bad=((v[A:]>eps+1e-9)|(q*u[A:]>eps+1e-9))&used; nb=bad.sum(0); bound=q*U/mu
            assert (nb<=bound+1e-6).all(),(nb,bound)
            if nb.sum(): assert np.nonzero(bad.any(1))[0].max()+1<=A*nb.sum()
            i=np.argmax(nb/np.maximum(bound,1e-9)); worst[0 if eps==0 else 1]=max(worst[0 if eps==0 else 1],(nb/np.maximum(bound,1e-9)).max())
        done+=1
    print("A ok: 60 random webs; largest (off years)/(bound): exact %.2f, with errors %.2f"%tuple(worst[:2]))

    report("one species M=4, best constant",[1],[1],[4],[[0]],[[4]],x=[[brentq(lambda x:(1+5*x)*np.exp(5*x-4)-1,0,1)]]*2)
    report("one species M=4, best pulse",[1],[1],[4],[[0]],[[4]])
    report("all-webs predator-prey",[1,1],[1.4,1],[3,4],[[0,.4],[0,0]],[[0,0],[1,.8]])
    report("P=1/3, M=2 pair",[1,1],[1.4,1.6],[4.5,5.5],[[0,1/3],[0,0]],[[0,0],[2,0]])
    # (B) is needed: q=1, self-gain P=2 at lag 1, r=-1, breeding age 1, target 2 (share left 1/e): starts below 1 die out
    for b0,end in ((1.01,2.),(.99,0.)):
        b=b0
        for t in range(3000): b=hinv(1.,min(b,2*np.exp(2+1-2*b))*np.exp(-1+2*b))
        assert abs(b-end)<1e-6
    print("Remark 1: starts above 1 reach the target, starts below 1 die out")

    # C. Theorem 3 (ii): fixed shares of a best constant cull, random webs and timings, average over the last 2000 of 4000 years
    rng=np.random.default_rng(3)
    c=0; up=0; low=0; N=4000
    while c<120:                              # constants, random timings
        W=web(); n,A,q,P,M,T,kp,km=W; r=rng.uniform(.5,6,n); p=rng.uniform(.3,3,n); H=np.diag(q)+M-P
        f=lambda x:-(p*x*(1-np.exp(H@x-r))).sum()
        o=min((minimize(f,rng.uniform(0,2,n),bounds=[(0,40)]*n,method='L-BFGS-B',options=dict(ftol=1e-15,gtol=1e-9)) for _ in range(6)),key=lambda o:o.fun)
        x=o.x; E=np.exp(H@x-r)
        if x.min()<1e-3 or x.max()>39 or E.max()>=1: continue
        Y=-o.fun; b=np.zeros((N+A,n)); b[:A]=x*np.exp(rng.uniform(-3,1,(A,n))); lost=0.; tot=0.
        for t in range(N):
            a=b[t+A-T,np.arange(n)]; b[t+A]=hinv(q,E*a*np.exp(r-Lval(b,t,P,M,kp,km,A))); 
            if t>=N//2: tot+=(p*(1-E)*a).sum()
        av=tot/(N-N//2); assert av>=Y-0.02*Y,(av,Y); c+=1; up+=av>1.001*Y; low=min(low,av/Y-1)
    print(c,"constants: average/Y* never below 1%+.1e; strictly larger (above 0.1%%): %d"%(low,up))
    # D. Theorem 2: the rule with errors in applying it, loss against its bound
    for p,q,r,P,M in [([1,1],[1.4,1],[3,4],[[0,.4],[0,0]],[[0,0],[1,.8]]),([1.],[1.],[4.],[[0.]],[[4.]])]:
        p,q,r,P,M=[np.array(a,float) for a in (p,q,r,P,M)]; n=len(q); x,V=best(p,q,r,P,M); E=np.where(x>0,EE(x,q,r,P,M),0)
        G=1+(P+M)@(1/q); lam=-np.log(E.max(0)); print("x",x,"V",V,"G",G,"lam",lam)
        for eps in (.02,.1,.2):
            ok=(eps*(1+G)<lam).all(); b=[x[0]*.1,x[1]*.1]; tot=0; NN=20000
            for t in range(NN):
                X=x[t%2]; L=M@b[-1]-P@b[-2]; s=np.minimum(b[-2],X*np.exp(q*X-r+L+rng.uniform(-eps,eps,n))*(X>0))
                if t>=100: tot+=(p*(b[-2]-s)).sum()
                b.append(hinv(q,s*np.exp(r-L)))
            J=tot/(NN-100); bd=.5*(p*x*E*phi(eps*G)).sum(); print("  eps",eps,"mu>0",ok,"loss %.6f bound %.6f"%(V-J,bd))
            if ok: assert -1e-3<V-J<=bd+1e-3
