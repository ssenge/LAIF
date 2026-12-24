"""One neuron: greedy search for a large change D of the output, |leaky sums of nu| <= M. Exact rational arithmetic; asserts |D| < M + 1."""
import numpy as np, math
from fractions import Fraction as F
rng=np.random.default_rng(3)
def trunc(x): return math.floor(x) if x>=0 else -math.floor(-x)
for M in (F(1,2),F(1),F(3,2),F(2),F(5)):
  top=F(0)
  for r in range(1500):
    u=v=p=D=F(0)
    for s in range(12):
        be=F(int(rng.integers(0,101)),100)
        best=None
        for _ in range(12):     # greedy choice
            q=M*F(int(rng.choice([-20,20,int(rng.integers(-20,21))])),20); x=F(int(rng.integers(-300,301)),100)+F(int(rng.integers(-2,3)),1000)
            if rng.random()<.5: x=F(round(x))-F(1,1000)*int(rng.integers(0,2))
            nu=q-be*p; k=trunc(x); k2=trunc(be*v+(x-be*u)+nu); Dn=be*D+k2-k
            assert abs(Dn)<M+1
            if best is None or abs(Dn)>abs(best[0]): best=(Dn,x-k,be*v+(x-be*u)+nu-k2,q)
        D,u,v,p=best; assert D==p+u-v; top=max(top,abs(D))
  print('M',float(M),'largest |D| %.4f'%float(top),'bound',float(M+1),'earlier bound',float(M+2))
