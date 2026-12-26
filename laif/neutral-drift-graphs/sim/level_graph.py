"""Level network of Theorem 1 and the lower bound of Theorem 2. Scaled time: walk v->u at rate 1/deg u; T_N = N * scaled time."""
import numpy as np, itertools, random, math
from scipy.linalg import expm
def sizes(N):
    L=int(math.log2(N+1))-1; return [2**i for i in range(L)]+[N-2**L+1]
def degs(n): return [sum(n[max(i-1,0):i+2])-1 for i in range(len(n))]
def fam(N):
    n=sizes(N); lev=[i for i,m in enumerate(n) for _ in range(m)]
    return np.array([[float(u!=v and abs(lev[u]-lev[v])<2) for u in range(N)] for v in range(N)]),lev
def coal(adj):                      # exact T_N in steps, 2^N states
    N=len(adj); d=adj.sum(1); S=[s for s in range(1<<N) if bin(s).count('1')>1]; ix={s:i for i,s in enumerate(S)}
    M=np.zeros((len(S),)*2)
    for s,i in ix.items():
        for v in range(N):
            if s>>v&1:
                for u in range(N):
                    if adj[v,u]:
                        t=(s&~(1<<v))|1<<u; r=1/(N*d[u]); M[i,i]+=r
                        if t in ix: M[i,ix[t]]-=r
    return np.linalg.solve(M,np.ones(len(S)))[ix[(1<<N)-1]]
def pair(n):                        # generator of two distinct walkers, by level
    m=len(n); d=degs(n); S=[(i,j) for i in range(m) for j in range(m) if i!=j or n[i]>1]; ix={s:k for k,s in enumerate(S)}
    Q=np.zeros((len(S),)*2)
    for (i,j),k in ix.items():
        for a,b,mk in ((i,j,lambda x:(x,j)),(j,i,lambda x:(i,x))):
            for c in range(max(a-1,0),min(a+2,m)):
                free=n[c]-(c==a)-(c==b); Q[k,k]-=(free+(c==b))/d[c]
                if free: Q[k,ix[mk(c)]]+=free/d[c]
    return Q,ix
def union(N,h=.25):                 # upper bound: N * int min(1, sum_x P(tau_{x,0}>t)) dt, left sums
    n=sizes(N); Q,ix=pair(n); P=expm(Q*h); f=np.ones(len(Q)); w=np.zeros(len(Q)); tot=0
    for i in range(1,len(n)): w[ix[(i,0)]]=n[i]
    while (g:=w@f)>1e-9: tot+=h*min(1,g); f=P@f
    return N*tot
def simulate(N,rng):                # coalescing walks, one sample, in steps
    n=sizes(N); d=degs(n); m=len(n); occ=[set(range(k)) for k in n]
    out=[sum(n[c]/d[c] for c in range(max(i-1,0),min(i+2,m)))-1/d[i] for i in range(m)]; t=0; left=N
    while left>1:
        w=[len(occ[i])*out[i] for i in range(m)]; t+=rng.expovariate(sum(w))
        i=rng.choices(range(m),w)[0]; v=rng.choice(tuple(occ[i])); C=range(max(i-1,0),min(i+2,m))
        while True:
            c=rng.choices(C,[n[c]/d[c] for c in C])[0]; u=rng.randrange(n[c])
            if (c,u)!=(i,v): break
        occ[i].remove(v)
        if u in occ[c]: left-=1
        else: occ[c].add(u)
    return N*t
if __name__=='__main__':
    # constants of Lemma 1
    for N in range(3,5000):
        n=sizes(N); d=degs(n); a=[x/y for x,y in zip(n,d)]; assert sum(n)==N and 2/15<=min(a) and max(a)<=1
    # level chain agrees with the full pair chain
    for N in (5,7,12,15):
        A,lev=fam(N); d=A.sum(1); R=A/d; G=R-np.diag(R.sum(1)); I=np.eye(N); K=np.kron(G,I)+np.kron(I,G)
        k=[x*N+y for x in range(N) for y in range(N) if x!=y]; h=np.linalg.solve(-K[np.ix_(k,k)],np.ones(len(k)))
        Q,ix=pair(sizes(N)); H=np.linalg.solve(-Q,np.ones(len(Q)))
        assert all(abs(h[q]-H[ix[(lev[z//N],lev[z%N])]])<1e-8 for q,z in enumerate(k))
    # Theorem 2 on all connected graphs with 3..5 vertices
    worst=9
    for N in (3,4,5):
        E=list(itertools.combinations(range(N),2))
        for s in range(1<<len(E)):
            A=np.zeros((N,N))
            for k,(u,v) in enumerate(E): A[u,v]=A[v,u]=s>>k&1
            if (np.linalg.matrix_power(A+np.eye(N),N)==0).any(): continue
            d=A.sum(1); W=(1/d).sum(); T=coal(A); assert T>=(N-1)**2-1e-7; worst=min(worst,T/(N*d.min()*W*(1-(1/d**2).sum()/W**2)/2))
    print('Theorem 2: min T/bound, N<=5:',worst); assert worst>=1-1e-9
    print('exact N=7:',coal(fam(7)[0]),'simulated',np.mean([simulate(7,random.Random(i)) for i in range(4000)]),'union',union(7),'K_7: 36')
    for N in (15,31,63,127,255,511,1023,2**14-1,2**20-1,2**30-1):
        Q,_=pair(sizes(N)); M=np.linalg.solve(-Q,np.ones(len(Q))).max(); L=len(sizes(N))-1; u=union(N)
        line=[N,'union/(N-1)^2 %.4g'%(u/(N-1)**2),'union/(N L^3) %.3f'%(u/N/L**3),'pair M/L^2 %.3f'%(M/L**2)]
        if N<1000: x=[simulate(N,random.Random(i)) for i in range(60 if N<200 else 12)]; line.append('sim/(N-1)^2 %.3f +- %.3f'%(np.mean(x)/(N-1)**2,np.std(x)/len(x)**.5/(N-1)**2))
        print(*line,sep=' | ',flush=True)
    f=next(N for N in range(100,2000) if union(N,.5)<(N-1)**2); print('first N in 100.. with union bound (left sums, step 0.5) below (N-1)^2:',f)
