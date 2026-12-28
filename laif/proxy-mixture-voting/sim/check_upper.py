# Exact checks for PROOF.md: Proposition 2 (8-vertex system) and the arithmetic in the proof of Theorem 1.
from fractions import Fraction as F
from itertools import permutations
def tour(y):
    w={}
    def put(a,b,v): a%=8;b%=8; assert (a,b) not in w; w[a,b]=v; w[b,a]=1-v
    for t in range(8): put(t,t+1,y)
    for a,b in ((0,2),(0,4),(0,6),(2,4),(2,6),(4,6),(1,5),(3,7)): put(a,b,F(1,2))
    for a in (1,3,5,7):
        put(a,a+2,F(72,100))
        for c in (a+3,a+5): put(a,c,F(49,100))
    assert len(w)==56; return w
def check(lam):
    y=(lam/2+1/lam)/2; w=tour(y); assert lam/(1+lam)<y<1/lam
    for t in range(8):
        j=(t+1)%8; R={j}                                             # reachable set of t+1 in G(t+1,t), computed from the definition
        while True:
            new={b for b in range(8) if b not in R and any(a!=t and w[b,j]<=lam*w[a,t] for a in R)}
            if not new: break
            R|=new
        assert t not in R
        assert R=={(t+s)%8 for s in (range(1,7) if t%2==0 else (1,2))}
    for a,b,c in permutations(range(8),3): assert w[a,c]>=w[a,b]+w[b,c]-1
for lam in (F(139,100),F(7,5),F(141,100),F(1414,1000),F(14142135,10**7)): check(lam)
# Theorem 1: lambda^2 = 2-2(1+sqrt2)^(1-m); (1+sqrt2)^(-n) = |a-b sqrt2| with (1+sqrt2)^n = a+b sqrt2
for m in range(5,200):
    a,b=1,0
    for _ in range(m-1): a,b=a+2*b,a+b
    k_hi=F(1,a)                                                       # (1+sqrt2)^(1-m) < 1/a
    lam2_lo=2-2*k_hi
    assert lam2_lo>F(1393,1000)**2 or m==5
    if m==5: assert (a,b)==(17,12) and 2-2*F(295,10000)>F(1393,1000)**2 and (17-F(295,10000))**2<288   # 17-12sqrt2 < 0.0295
assert F(1393,1000)**3*F(393,1000)>1
print("all checks passed")
