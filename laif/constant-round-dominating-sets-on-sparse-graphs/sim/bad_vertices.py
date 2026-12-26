"""Step 3 of Theorem 1: the probability that a vertex of positive dual weight lies in a good branch set is at
least c = eta/(4(K+2)), with facts (a), (b), (c) of Step 2. Exact probabilities, optimal and other weights y.
Runs in about one minute. Needs numpy and scipy."""
import numpy as np, itertools, random
from scipy.optimize import linprog
def G(n,E):
    N=[set() for _ in range(n)]
    for a,b in E:
        if a!=b: N[a].add(b); N[b].add(a)
    return N
def star(k): return G(k+1,[(0,i) for i in range(1,k+1)])
def subK(k):
    E=[];n=k
    for a,b in itertools.combinations(range(k),2): E+=[(a,n),(n,b)];n+=1
    return G(n,E)
def ppow(n,r): return G(n,[(i,j) for i in range(n) for j in range(i+1,min(n,i+r+1))])
def pg(q):
    P=[]
    for v in itertools.product(range(q),repeat=3):
        if any(v) and next(x for x in v if x)==1: P.append(v)
    m=len(P);return G(2*m,[(i,m+j) for i in range(m) for j in range(m) if sum(a*b for a,b in zip(P[i],P[j]))%q==0])
def twins(k,h): return G(h+k,[(i,h+j) for i in range(h) for j in range(k)])
def rnd(n,p): return G(n,[e for e in itertools.combinations(range(n),2) if random.random()<p])
def mat(N): 
    n=len(N);A=np.eye(n)
    for i in range(n):
        for j in N[i]: A[i,j]=1
    return A
def ys(A):
    n=len(A)
    yield linprog(np.ones(n),-A,-np.ones(n),bounds=[(0,1)]*n).x
    for _ in range(3):
        yield linprog(np.random.rand(n),-A,-np.ones(n),bounds=[(0,1)]*n).x
    for _ in range(3):
        w=np.random.rand(n)**3; w=np.minimum(1,w/np.min(A@w)); yield w
    yield np.ones(n)
def einv(ps):
    d=np.array([1.])
    for p in ps: d=np.convolve(d,[1-p,p])
    return sum(d[k]/(1+k) for k in range(len(d)))
cnt=0;worst=9
def test(N):
    global cnt,worst
    n=len(N);A=mat(N)
    for y in ys(A):
        y=np.clip(y,0,1); cov=A@y; assert cov.min()>1-1e-7
        for eta in (.05,.2,.5):
          for v in range(n):
            nb=sorted(N[v])
            if not nb: continue
            r=linprog(np.ones(n),-A[nb],-(1-eta)*np.ones(len(nb)),bounds=[(0,t) for t in y]); assert r.status==0
            Pv=r.fun
            if Pv<=1+1e-6: continue
            # dual: z on N(v), lam>=(z(N[w])-1)^+
            k=len(nb); obj=np.r_[-(1-eta)*np.ones(k),y]
            C=np.hstack([A[:,nb],-np.eye(n)])
            d=linprog(obj,C,np.ones(n),bounds=[(0,None)]*(k+n)); assert abs(-d.fun-Pv)<1e-5,(d.fun,Pv)
            z=np.zeros(n);z[nb]=d.x[:k]
            O={w for w in range(n) if (A@z)[w]>1+1e-7}
            assert z.sum()>=Pv-1e-5 and v in O and z.max()<=1+1e-6
            for K in (max(cov),float(np.median(cov)),1.0):
              c=eta/(4*(K+2))
              for u in nb:
                if z[u]<1e-6: continue
                assert sum(y[w] for w in (N[u]|{u})-O)>=eta-1e-5
                if cov[u]>K+1e-9: continue  # in U: singleton
                M=N[u]-O; assert v not in M
                pr=(y[u]/2 if u not in O else 0)+(1-y[u]/2)*sum(y[s]/2*einv([y[t]/2 for t in N[u]-{s,v}]) for s in M)
                assert pr>=c-1e-7,(pr,c)
                pr=min(pr,.5); worst=min(worst,pr/c);cnt+=1
random.seed(1);np.random.seed(1)
for g in [star(30),subK(8),subK(12),ppow(30,3),ppow(40,6),pg(2),pg(3),pg(5),twins(15,2),twins(20,5)]+[rnd(random.randint(6,30),random.choice([.08,.15,.3,.6])) for _ in range(150)]: test(g)
print(cnt,"checks, min Pr/c",worst)
