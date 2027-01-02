"""P(M<=B) exactly: for each z solve the killed product chain. W symmetric conductances, pi prop. to m (generator W/m)."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def prob(W,m,lam=1.0,zs=None,full=False):
    W=np.array(W,float); np.fill_diagonal(W,0); m=np.asarray(m,float); pi=m/m.sum(); n=len(m)
    L=sp.csr_matrix(W/m[:,None]-np.diag(W.sum(1)/m)); I=sp.identity(n,format='csr')
    A=(sp.kron(L,I)+lam*sp.kron(I,L)).tocsr(); x,y=np.divmod(np.arange(n*n),n); pp=pi[x]*pi[y]
    out=np.zeros(n)
    for z in (range(n) if zs is None else zs):
        free=(x!=y)&(x!=z)&(y!=z); u=(x==y).astype(float)
        f=np.flatnonzero(free)
        if len(f): u[f]=sl.spsolve(A[f][:,f].tocsc(),-A[f]@(u*(~free)))
        out[z]=pp@u
    return out if full or zs is not None else pi@out
def cyc(n):
    W=np.zeros((n,n)); i=np.arange(n); W[i,(i+1)%n]=W[(i+1)%n,i]=1; return W
def path(n):
    W=cyc(n); W[0,-1]=W[-1,0]=0; return W
if __name__=="__main__":
    for n in (2,3,6): # complete graph: P = 1/n + (1-1/n)(1-2/n) /2 + 0
        assert abs(prob(np.ones((n,n)),np.ones(n))-(1/n+(1-1/n)*(1-2/n)/2))<1e-10 or print(n,prob(np.ones((n,n)),np.ones(n)))
    for n in (10,20,40,80): print('cycle',n,prob(cyc(n),np.ones(n),zs=[0])[0],' lam0',prob(cyc(n),np.ones(n),0.0,zs=[0])[0])
    for n in (10,20,40): print('path',n,prob(path(n),np.ones(n)),' lam0',prob(path(n),np.ones(n),0.0))
    # star with k arms of length l
    for k,l in ((3,8),(6,6),(12,4)):
        n=k*l+1; W=np.zeros((n,n))
        for a in range(k):
            p=0
            for j in range(l): q=1+a*l+j; W[p,q]=W[q,p]=1; p=q
        print('spider',k,l,prob(W,np.ones(n)),prob(W,W.sum(1)))
    rng=np.random.default_rng(1); from scipy.optimize import minimize
    for n in (3,4,5,6):
        best=1
        for t in range(6):
            iu=np.triu_indices(n,1)
            def F(v):
                W=np.zeros((n,n)); W[iu]=np.exp(np.clip(v[n:],-12,12)); return prob(W+W.T,np.exp(np.clip(v[:n],-12,12)))
            r=minimize(F,rng.normal(0,1,n+len(iu[0])),method='L-BFGS-B',options=dict(maxiter=40 if n<6 else 15))
            if r.fun<best: best=r.fun; b=r.x
        print('opt',n,best,np.round(b-b[0],1)[:n],np.round(b[n:],1),flush=True)
