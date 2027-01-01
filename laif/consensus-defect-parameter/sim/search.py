"""Exploration: flow f'=Sf-f on small weighted graphs. ratio = (halving time of osc) * kappa.  argv: p k range seconds seed"""
import numpy as np, sys, time, itertools
p,k,rg,secs,seed=float(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
rng=np.random.default_rng(seed)
def S(C,f):                                   # weighted p-means by bisection
    lo=np.full(len(f),f.min());hi=np.full(len(f),f.max())
    for _ in range(60):
        x=(lo+hi)/2;d=x[:,None]-f[None,:];s=(C*np.sign(d)*abs(d)**(p-1)).sum(1)
        hi=np.where(s>0,x,hi);lo=np.where(s>0,lo,x)
    return (lo+hi)/2
def solve(C,al,b,x,free):
    """sum_v C_uv phi(al x_u - b_u - x_v)=0 on free; others fixed. Linearize S (M-matrix), damped."""
    res=lambda x:np.where(free,al*x-b-S(C,x),0.)
    r=res(x);I=np.eye(len(x))
    for it in range(60):
        nr=abs(r).max()
        if nr<1e-9*max(1e-3,abs(b).max(),np.ptp(x)*(al-1+1e-7)): return x,True
        m=S(C,x);w=C*(abs(m[:,None]-x[None,:])+1e-10*(np.ptp(x)+1e-30))**(p-2);P=w/w.sum(1,keepdims=True)
        J=al*I-P;J[~free]=I[~free];dx=np.linalg.solve(J,-r);s=1.
        while s>1e-4:
            r2=res(x+s*dx)
            if abs(r2).max()<nr*(1-.1*s):break
            s/=2
        else:return x,False
        x=x+s*dx;r=r2
    return x,False
def W(C,A):                                   # w=1+Sw off A
    x=np.where(A,0.,1.);free=~A;tau=1.
    for _ in range(200):                      # implicit flow with growing step
        y,ok=solve(C,1+1/tau,np.where(free,1+x/tau,0),x,free)
        if not ok:
            tau/=4
            if tau<1e-3:return None
            continue
        if np.ptp(y)<1.0001*np.ptp(x) and tau>100*np.ptp(y):return y.max()
        x=y;tau*=3
    return None
def H(C):
    best=0;k=len(C)
    for b in range(1,2**(k-1)):
        A=np.array([(b>>i)&1 for i in range(k)],bool)
        a=W(C,A);c=W(C,~A)
        if a is None or c is None:return None
        best=max(best,min(a,c))
    return best
def half(C,f):
    t=0;tau=.05;f=(f-f.min())/np.ptp(f)
    for _ in range(600):
        g,ok=solve(C,1+1/tau,f/tau,f,np.ones(len(f),bool))
        if not ok:
            tau/=3
            if tau<1e-6:return None
            continue
        if np.ptp(g)<=.5:return t+tau*(np.ptp(f)-.5)/(np.ptp(f)-np.ptp(g))
        t+=tau;f=g;tau=.08*max(t,1)
    return None
def worst(C,f=None,n=25):
    best,bf=0,None
    c=[rng.random(k) for _ in range(4)]+[rng.integers(0,2,k)*1. for _ in range(6)]+([f] if f is not None else [])
    for i in range(n):
        g=c[i] if i<len(c) else bf+rng.normal(size=k)*10**rng.uniform(-3,0)
        if np.ptp(g)<1e-9:continue
        h=half(C,g)
        if h and h>best:best,bf=h,(g-g.min())/np.ptp(g)
    return best,bf
def rnd():
    X=rng.uniform(-rg,rg,(k,k));X=np.triu(X,1);return X+X.T
t0=time.time();cur=None;n=0
while __name__=="__main__" and time.time()-t0<secs:
    if cur is None or rng.random()<.15:X=rnd();f=None
    else:
        X=cur[1].copy();i,j=rng.choice(k,2,replace=False);X[i,j]=X[j,i]=X[i,j]+rng.normal()*rng.choice([.2,1,3]);X=np.clip(X,-rg,rg);f=cur[2]
    C=10.**X;np.fill_diagonal(C,0);h=H(C);n+=1
    if h is None:continue
    T,bf=worst(C,f)
    if bf is not None and (cur is None or T/h>cur[0]):cur=(T/h,X,bf,T,h)
if __name__=="__main__":print("p",p,"k",k,"range",rg,"graphs",n,"best T*kappa~T/H",cur[0],"T",cur[3],"H",cur[4]);print(np.round(cur[1],2).tolist(),np.round(cur[2],3).tolist())
