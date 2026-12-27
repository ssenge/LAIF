# Second implementation of the estimator of Theorem 1, exact model of the page.
# usage: theorem1.py alpha d firstseed nseeds
import numpy as np, sys
al,d,s0,ns=map(int,sys.argv[1:])
def est(X):
    """returns dict name->unit vector: 'thm1' (centred weights), 'v1' (subtract fbar*I), and U"""
    n=len(X); m=n//2; A,B=X[:m],X[m:2*m]
    U=np.linalg.eigh(A.T@A)[1][:,-1]; y=B@U; PB=B-y[:,None]*U
    P=np.eye(d)-np.outer(U,U); N=int(np.ceil(al**0.125)); best={}
    for i in range(1,N*N+1):
        for tr in (np.cos,np.sin):
            f=tr(i/N*y); fb=f.mean(); W=(PB.T*f)@PB/m
            C=(PB.T@PB)/m if i==1 and tr is np.cos else C0
            C0=C
            g=PB.T@(f-fb)/m
            for nm,M in (('thm1',W-fb*C),('v1',W-fb*P)):
                e,V=np.linalg.eigh(M); k=np.argmax(np.abs(e))
                for val,w,tag in ((abs(e[k]),V[:,k],'A'),(np.linalg.norm(g),g/np.linalg.norm(g),'B')):
                    if nm not in best or val>best[nm][0]: best[nm]=(val,w,f'{tr.__name__}{i/N:g}{tag}')
    return U,best
R={}
for sd in range(s0,s0+ns):
    r=np.random.default_rng([987,sd]); n=2*(al*d//2)
    u,v=r.standard_normal((2,d)); a,b=u/d**.5,v/d**.5
    lam=r.standard_normal(n); Z=r.standard_normal((n,d)); xi=np.where(r.random(n)<.5,1.,-1.)
    K=np.where(r.random(n)<.2,2.,-.5)
    laws={'dependent |lam|xi':abs(lam)*xi,'control: |lam| permuted':abs(r.permutation(lam))*xi,'skew':np.sign(lam)*K}
    S=np.eye(d)-1/(2+2**.5)*np.outer(b,b)     # E nu^2 = 1: E/(1+E+sqrt(1+E)), literally eq. (2)
    for nm,nu in laws.items():
        X=lam[:,None]*a+(nu[:,None]*b+Z)@S
        U,best=est(X)
        R.setdefault(nm,[]).append([abs(U@a)/np.linalg.norm(a)]+[abs(best[q][1]@b)/np.linalg.norm(b) for q in ('thm1','v1')]+[best['thm1'][2],best['v1'][2]])
print(f'alpha {al} d {d} seeds {ns}; chance mean |overlap| {(2/np.pi/d)**.5:.3f}')
for nm,q in R.items():
    o=np.array([t[:3] for t in q],float); se=o.std(0,ddof=1)/ns**.5; m=o.mean(0)
    print(f'  {nm:24s} U {m[0]:.3f} | thm1 {m[1]:.3f} +- {se[1]:.3f} (median {np.median(o[:,1]):.3f}, range {o[:,1].min():.3f}-{o[:,1].max():.3f}, >.2: {(o[:,1]>.2).sum()}/{ns}) | v1 {m[2]:.3f} +- {se[2]:.3f}',
      'picks',{k:[t[3] for t in q].count(k) for k in sorted({t[3] for t in q})},'v1',{k:[t[4] for t in q].count(k) for k in sorted({t[4] for t in q})},flush=True)
