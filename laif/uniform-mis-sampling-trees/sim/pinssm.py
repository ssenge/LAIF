"""Gadgets of degree at most 3 with pinned vertices: influence along a spine that carries them decays slowly. Shows why Lemma 1 asks for regular vertices."""
import itertools, math
from fractions import Fraction as F
def comb(ch):
    A=B1=B2=1
    for a,b,c in ch: A*=b+c; B1*=a+b; B2*=b
    return (A,B1-B2,B2)
def pins(v):
    a,b,c=v; out=[v]
    if b+c>0: out.append((0,b,c))        # spin pinned 0 (still must be dominated)
    if a>0: out.append((a,0,0))          # spin pinned 1
    return out
# explicit recursive gadget (every vertex has <=2 children): e = pinned-out root with ratio rho=c/b;
# d = unpinned with two children e; c = unpinned with two children d; u = pinned-out with two children c.
g=(F(0),F(1),F(1))                       # pinned-out root over a single leaf... seed: (0,b,c)
def pin0(v): return (F(0),v[1],v[2])
best=[]
for h in range(4):
    d=comb([g,g]); c=comb([d,d]); g=pin0(comb([c,c]))
    rho=g[2]/g[1]; best.append(float(rho)); print('gadget depth %d: rho=c/b=%.4g'%(3*(h+1),float(rho)))
assert best[-1]>1e6 and all(x<y for x,y in zip(best,best[1:]))
def M(r,t): return [[0,r,r],[1,1-t,0],[0,t,0]]
def mul(P,x): return [sum(P[i][k]*x[k] for k in range(3)) for i in range(3)]
def dH(x,y):
    r=[math.log(x[i]/y[i]) for i in range(3) if x[i]>0]; return max(r)-min(r)
for R in [10.0,100.0,1000.0,10000.0]:
    x=[1,0,0]; y=[0,1,0]            # bottom pinned in / out
    for _ in range(5): x=mul(M(R,1.0),x); y=mul(M(R,1.0),y)
    d0=dH(x,y); steps=0
    while dH(x,y)>d0*1e-3 and steps<10**5:
        x=mul(M(R,1.0),x); y=mul(M(R,1.0),y); s=sum(x); x=[v/s for v in x]; s=sum(y); y=[v/s for v in y]; steps+=1
    print('R=%g: steps to shrink influence by 1e3: %d (sqrt R = %.0f)'%(R,steps,R**.5))
    assert steps>=0.5*R**.5
