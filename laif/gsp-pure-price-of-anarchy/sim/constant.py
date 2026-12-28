"""Exact rational checks of Lemma 1: the constant, and the examples with the orders (2,3,1) and (2,3,...,n,1)."""
from fractions import Fraction as Q
q=lambda z: z**4+z**3-22*z**2-87*z+24
lo,hi=Q(2591334158,10**10),Q(2591334159,10**10)
assert q(lo)>0>q(hi)      # the derivative 4z^3+3z^2-44z-87 is negative on [0,1], as 4+3 < 87
x,al=Q(1458308,10**7),Q(4704721,10**7)
for n in range(3,9):
    a=[Q(1),al/(1-x)]+[al]*(n-2); v=[Q(1),1-al,x]+[Q(0)]*(n-3); pi=list(range(1,n))+[0]; b=[1-al,x]+[Q(0)]*(n-2); p=b[1:]+[Q(0)]   # b: bids by slot
    assert a==sorted(a,reverse=True) and v==sorted(v,reverse=True) and b==sorted(b,reverse=True) and all(b[k]<=v[pi[k]] for k in range(n))
    for s in range(n):
        w=v[pi[s]]; u=a[s]*(w-p[s]); assert u>=0
        for t in range(n):
            if t<s: assert u>=a[t]*(w-b[t])      # move up: pay the bid of the bidder who sits there
            if t>s: assert u>=a[t]*(w-p[t])      # move down: pay what the bidder there pays
    r=sum(s*t for s,t in zip(a,v))/sum(a[k]*v[pi[k]] for k in range(n)); assert r>1+lo and r<1+hi
    print("n",n,"order",[k+1 for k in pi],"equilibrium, ratio",float(r))
print("checked: 1.2591334158 < r < 1.2591334159")
