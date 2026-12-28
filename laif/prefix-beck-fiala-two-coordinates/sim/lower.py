from fractions import Fraction as F
import math
for d in (2,3,4,5,10,25,50):
    g=F(1,d); s=(1-g)/2; K=math.ceil(3*s/g)
    seq=[(s,F(0))]+[(1-g,(-g if k%2==0 else g)) for k in range(K)]
    assert all(abs(a)+abs(b)<=1 for a,b in seq)
    R={(F(0),F(0)):F(0)}
    for a,b in seq:
        N={}
        for (x,y),m in R.items():
            for e in (1,-1):
                p=(x+e*a,y+e*b); w=max(m,abs(p[0]),abs(p[1]))
                if p not in N or w<N[p]: N[p]=w
        R=N
    print('g=1/%d n=%d value=%s 3s=%s float %.4f'%(d,K+1,min(R.values()),3*s,float(3*s))); assert 3*s<=min(R.values())<=F(3,2)
