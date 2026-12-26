# independent exact check: ordered histories, no multiset merging, explicit finite q too
import json,sys
from fractions import Fraction as Fr
from itertools import product
d=json.load(open('ub4.json'));D=d['D']
x=[Fr(a,D) for a in d['x']];pi=[Fr(a,D) for a in d['pi']];P=[[Fr(a,D) for a in r] for r in d['P']]
print('valid',sum(pi)==1,min(pi)>=0,all(sum(r)==1 and min(r)>=0 for r in P),x==sorted(x))
def mu(p,xs,k):
    F=Fr(0);s=Fr(0)
    for a,b in zip(xs,p): s+=a*((F+b)**k-F**k);F+=b
    return s
M=[mu(p,x,4) for p in P];print('M',[float(m) for m in M],'max<=1',max(M)<=1)
def bayes(q):   # q=0 -> limit; q>0 -> true finite laws, H_i seen reveals i; value incl. optimal continuation upper bound = max(H_i, stop)
    n=4;K=len(x)
    if q==0: h=[(1-m)/4 for m in M]; keep=Fr(1)
    else:
        H=[(1-(1-q)**n*m)/(1-(1-q)**n) for m in M]; keep=1-q
        assert min(H)>=1
        for p,Hi in zip(P,H):  # exact mean check
            assert mu([keep*a for a in p]+[q],x+[Hi],4)==1
        h=[q*a for a in H]     # accepting H_i is optimal: H_i>=1=mu_4>=any continuation
    # integer weights for speed: forward over ordered history
    pk=[[keep*r[k] for r in P] for k in range(K)]
    from functools import lru_cache
    def V(w,left):
        s=sum(a*b for a,b in zip(w,h))
        for k in range(K):
            w2=[a*b for a,b in zip(w,pk[k])]; t=sum(w2)
            if t==0: continue
            acc=x[k]*t
            s+= acc if left==1 else max(acc,V(w2,left-1))
        return s
    return V(pi,4)
v=bayes(Fr(0));print('limit',float(v),'%.12f'%v, v<Fr(80112612,10**8), v<Fr(80113,10**5))
v=bayes(Fr(1,10**9));print('q=1e-9 true laws','%.12f'%v, v<Fr(80112612,10**8))
