"""k-cap process on sparse Chung-Lu graphs with up to 10^6 vertices: share of the firing set outside of the k heaviest vertices, random start and start H."""
import numpy as np, scipy.sparse as sp, time, sys
def graph(n,tau,d,rng):
    a=1/(tau-1); w=(1-a)*d*(n/np.arange(1,n+1))**a; W=w.sum()
    # buckets of weights within factor 1.2; candidate pairs at pmax, then thinning
    b=[0]
    while b[-1]<n: b.append(max(b[-1]+1,int(np.searchsorted(-w,-w[b[-1]]/1.2,'right'))))
    U=[];V=[]
    for x in range(len(b)-1):
        for y in range(x,len(b)-1):
            s,s1,t,t1=b[x],b[x+1],b[y],b[y+1]
            q=min(1,w[s]*w[t]/W); N=(s1-s)*(t1-t)
            m=rng.binomial(N,q)
            if not m: continue
            if m>N//4: c=np.flatnonzero(rng.random(N)<q)
            else:
                c=np.unique(rng.integers(N,size=m))
                while len(c)<m: c=np.unique(np.concatenate([c,rng.integers(N,size=m-len(c))]))
            u=s+c//(t1-t); v=t+c%(t1-t)
            ok=rng.random(len(c))*q<np.minimum(1,w[u]*w[v]/W)
            if x==y: ok&=u<v
            U.append(u[ok].astype(np.int32));V.append(v[ok].astype(np.int32))
    U=np.concatenate(U);V=np.concatenate(V)
    A=sp.csr_matrix((np.ones(2*len(U),np.float32),(np.concatenate([U,V]),np.concatenate([V,U]))),shape=(n,n))
    return A,w
def run(A,n,k,S,T=60):
    x=np.zeros(n,np.float32);x[S]=1;hist=[];sets=[]
    for t in range(T+1):
        S=np.flatnonzero(x); hist.append((S>=k).sum()/k); sets.append(S)
        for p in (1,2):
            if t>=p and np.array_equal(S,sets[t-p]): return hist,t-p,p
        key=(A@x).astype(np.int64)*n+np.arange(n)   # ties go to the LIGHTEST vertex
        x=np.zeros(n,np.float32);x[np.argpartition(key,n-k)[n-k:]]=1
    return hist,T,0
def show(tag,r):
    h,t,p=r; print(tag,'settle',t,'per',p,'out',' '.join(f'{v:.3f}' for v in h[:7]),'end',' '.join(f'{v:.3f}' for v in h[-2:]),flush=True)
if __name__=="__main__":
    # self-check: edge count matches the model
    rng=np.random.default_rng(1)
    A,w=graph(3000,2.5,5,rng); P=np.minimum(1,np.outer(w,w)/w.sum()); np.fill_diagonal(P,0)
    assert abs(A.nnz-P.sum())<6*P.sum()**.5 and A.max()==1 and A.diagonal().sum()==0
    t0=time.time()
    for n in (10**4,10**5,10**6):
        for d in (5,20):
            for tau in (2.2,2.5,2.8,3.2,3.5,4):
                if time.time()-t0>480: sys.exit('time')
                A,w=graph(n,tau,d,rng)
                for k in (int(n**.5),int(n**.7)):
                    print(f'n={n} d={d} tau={tau} k={k}')
                    show('  rnd',run(A,n,k,rng.choice(n,k,replace=False)))
                    show('  H  ',run(A,n,k,np.arange(k)))
