"""Exact E tau for the facilitation model (counts chain); compares growth with 1/(1-p^2)."""
import numpy as np, itertools, sys
import scipy.sparse as sp, scipy.sparse.linalg as sl
def comps(n,k):
    if k==1: yield (n,); return
    for a in range(n+1):
        for r in comps(n-a,k-1): yield (a,)+r
def run(N,th,kap,lam):
    # classes: 2*i+f, i=0..th ; absorbing set of the paper
    def absb(s):
        f=[s[2*i+1] for i in range(th+1)]
        return any(sum(f[k:])<=th-k for k in range(1,th+1)) or s[2*th]+sum(f)<=th
    S=[s for s in comps(N,2*(th+1)) if not absb(s)]; ix={s:i for i,s in enumerate(S)}
    r,c,v=[],[],[]; 
    for i,s in enumerate(S):
        out=0
        def add(t,w):
            nonlocal out; out+=w; j=ix.get(tuple(t))
            if j is not None: r.append(i);c.append(j);v.append(-w)
        for l in range(th+1):
            if s[2*l+1]: t=list(s); t[2*l+1]-=1; t[2*l]+=1; add(t,lam*s[2*l+1])
        if s[2*th]: t=list(s); t[2*th]-=1; t[1]+=1; add(t,kap*s[2*th])
        if s[2*th+1]:
            u=list(s); u[2*th+1]-=1
            t=[0]*len(s)
            for l in range(th+1):
                for f in (0,1): t[2*min(l+1,th)+f]+=u[2*l+f]
            t[1]+=1; add(t,kap*s[2*th+1])
        r.append(i);c.append(i);v.append(out)
    A=sp.csc_matrix((v,(r,c)),shape=(len(S),)*2)
    h=sl.spsolve(A,np.ones(len(S)))
    p=kap/(kap+lam); a=[0]*(2*th+2); a[2*th+1]=round(p*N); a[2*th]=N-a[2*th+1]
    return h[ix[tuple(a)]],len(S)
for th,Ns in ((1,range(6,27,4)),(2,range(6,13,2))):
  for kap in (1.,3.):
    p=kap/(kap+1); o=None
    for N in Ns:
        t,n=run(N,th,kap,1.); 
        print(th,kap,N,n,'Etau %.4g'%t,'' if o is None else 'growth per neuron %.4f'%((t/o[1])**(1/(N-o[0]))),'1/(1-p^2)=%.4f'%(1/(1-p*p)),'Etau*(1-p^2)^N=%.4g'%(t*(1-p*p)**N),flush=True); o=(N,t)
