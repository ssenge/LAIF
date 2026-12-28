"""Multiplicity of every eigenvalue in every S_n-type, from the orbit chains of all Young subgroups (Kostka inversion).
usage: iso.py n [maxsize]   prints size of each orbit chain, then for each lambda: {n(2n-5)(1-eigenvalue): multiplicity}"""
import sys,time,json
from fractions import Fraction
from functools import lru_cache
from clado import *
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
@lru_cache(None)
def kostka(l,m):           # SSYT shape l content m, remove horizontal strip of the last letter
    if not m: return int(not l)
    def strips(i,rest):
        if i==len(l): 
            if rest==0: yield ()
            return
        lo=l[i+1] if i+1<len(l) else 0
        for k in range(min(rest,l[i]-lo)+1):
            for s in strips(i+1,rest-k): yield (l[i]-k,)+s
    return sum(kostka(tuple(x for x in s if x),m[:-1]) for s in strips(0,m[-1]))
def spec(mu):              # float spectrum of the orbit chain, symmetrised by the stationary law, rounded to 1/6
    M=dense(mu,float); N=len(M)
    pi=np.linalg.lstsq(M.T-M[0].sum()*np.eye(N),np.zeros(N),rcond=None)[0] if 0 else None
    # detailed balance: pi_j/pi_i = M_ij/M_ji, spread over a search tree
    pi=np.zeros(N); pi[0]=1; q=[0]
    for i in q:
        for j in np.nonzero(M[i])[0]:
            if pi[j]==0: pi[j]=pi[i]*M[i,j]/M[j,i]; q.append(int(j))
    s=np.sqrt(pi); A=s[:,None]*M/s[None,:]; assert abs(A-A.T).max()<1e-9
    return np.linalg.eigvalsh((A+A.T)/2)
def nd(l):
    n=sum(l); from math import factorial
    c=[sum(1 for x in l if x>j) for j in range(l[0])]; h=1
    for i,x in enumerate(l):
        for j in range(x): h*=x-j+c[j]-i-1
    return factorial(n)//h
if __name__=="__main__":
    n=int(sys.argv[1]); mx=int(sys.argv[2]) if len(sys.argv)>2 else 10**9
    top=n*(2*n-5); res={}; err=0; t=time.time()
    for l in parts(n):     # reverse lexicographic: every l' dominating l comes earlier
        N=len(states(l))
        if N>mx: print("skipped",l,N); continue
        w=top-spec(l); r=np.rint(w*2)/2; err=max(err,abs(w-r).max())
        c=Counter(float(v) for v in r)
        for k,m in res.items():
            K=kostka(k,l)
            if K:
                for v,x in m.items(): c[v]-=K*x
        c={v:x for v,x in sorted(c.items()) if x}
        assert all(x>0 for x in c.values()),(l,c)
        res[l]=c; print(l,"dim",nd(l),"states",N,"mult",sum(c.values()),{(int(v) if v==int(v) else v):x for v,x in c.items()},flush=True)
    print("max distance to half-integers",err,"time",round(time.time()-t,1))
    json.dump({str(k):v for k,v in res.items()},open(f"iso{n}.json","w"))
    f=Counter()
    for l,c in res.items():
        for v,x in c.items(): f[v]+=x*nd(l)
    print("trees covered",sum(f.values()),"distinct",len(f)); print(sorted(f.items()))
