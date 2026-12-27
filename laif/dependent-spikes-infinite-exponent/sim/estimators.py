# Paired control: same u, v, z, lambda per seed; only the law of nu given lambda changes.
import numpy as np, sys
d=300; SEEDS=range(8)
def laws(l,r,n):
    xi=r.choice([-1.,1.],n); lp=r.standard_normal(n); tau=np.where(r.random(n)<.2,2.,-.5)
    return {'dep |l|xi':(l,abs(l)*xi),'indep |l2|xi':(l,abs(lp)*xi),'indep sign':(l,xi),
            'skew sgn(l)tau':(l,np.sign(l)*tau),'lognormal':(xi*np.exp(2*l),np.sin(np.pi*l))}
def top(A):
    W,V=np.linalg.eigh(A); i=np.argmax(abs(W)); return V[:,i],abs(W[i])
def direct(X,u,v):                       # direct weighting, no split
    n=len(X); uh=np.linalg.eigh(X.T@X/n)[1][:,-1]; y=X@uh
    f=y*y-np.mean(y*y); f/=1+y*y; f-=f.mean(); Y=X-np.outer(y,uh)
    return abs(np.linalg.eigh((Y*f[:,None]).T@Y/n)[1][:,-1]@v)
def split(X,u,v,al):                   # estimator of Theorem 1
    m=len(X)//2; uh=np.linalg.eigh(X[:m].T@X[:m]/m)[1][:,-1]; X2=X[m:]; y=X2@uh; Y=X2-np.outer(y,uh)
    N=int(np.ceil(al**.125)); best=(-1,)
    for i in range(1,N*N+1):
        for nm,f in (('cos',np.cos(i/N*y)),('sin',np.sin(i/N*y))):
            f=f-f.mean(); w,s=top((Y*f[:,None]).T@Y/m)
            if s>best[0]: best=(s,abs(w@v),nm+'%.2g'%(i/N)+'A')
            g=Y.T@f/m; s=np.linalg.norm(g)
            if s>best[0]: best=(s,abs(g@v)/s,nm+'%.2g'%(i/N)+'B')
    return abs(uh@u),best[1],best[2]
for al in map(int,sys.argv[1:]):
    n=al*d; R={}
    for sd in SEEDS:
        r=np.random.default_rng(sd); a=r.standard_normal(d)/d**.5; b=r.standard_normal(d)/d**.5
        l=r.standard_normal(n); Z=r.standard_normal((n,d)); u=a/np.linalg.norm(a); v=b/np.linalg.norm(b)
        for k,(la,nu) in laws(l,r,n).items():
            be={'lognormal':(1-np.exp(-2*np.pi**2))/2}.get(k,1.); s=(1+be)**.5
            T=np.outer(nu,b)+Z; X=np.outer(la,a)+T-(1-1/s)*np.outer(T@b,b)   # S = I-(1-1/s) bb^T, as in the page
            R.setdefault(k,[]).append((direct(X,u,v),)+split(X,u,v,al))
    for k,q in R.items():
        o=np.array([t[:3] for t in q]); print(al,k.ljust(15),'direct %.3f+-%.3f | u %.3f split %.3f+-%.3f'%(o[:,0].mean(),o[:,0].std(ddof=1)/len(q)**.5,o[:,1].mean(),o[:,2].mean(),o[:,2].std(ddof=1)/len(q)**.5),[t[3] for t in q][:4],flush=True)
