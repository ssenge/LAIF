"""S_k((1+X)^n,p)>0 for all p>=2 (arb enclosures). S=1+sum (-1)^i c_i^p, c_i<1."""
import sys
from math import comb
from flint import arb, ctx
ctx.prec=120
def cs(n,k):
    s=(arb(comb(n,k-1))/comb(n,k+1)).sqrt()
    return [(abs(i),arb(comb(n,k+i))/comb(n,k)*s**i) for i in range(-k,n-k+1) if i]
def S(c,p): return 1+sum((-1)**i*(p*v.log()).exp() for i,v in c)
for n in map(int,sys.argv[1:]):
    res=[]
    for k in range(1,n//2+1):
        c=cs(n,k); assert all(v<1 for _,v in c)
        P=arb(12); tail=1-sum((P*v.log()).exp() for i,v in c if i%2)   # decreasing odd terms: valid for all p>=12
        assert tail>0,(n,k,tail)
        lo,h,cnt,mn=2.0,2.0**-6,0,9.
        good=True
        while lo<12:
            v=S(c,arb(lo+h/2,h/2))
            if v>0: mn=min(mn,float(v.lower())); lo+=h; cnt+=1; h=min(2*h,.25)
            else:
                h/=2
                if h<1e-7: good=False; break
        res.append((k,good,'S(2)=%.5f'%float(S(c,arb(2)).mid()),cnt))
    print(n,res)
