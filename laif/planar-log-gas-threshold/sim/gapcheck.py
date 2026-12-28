"""Exact check of the level identities at a=2: T1, T2, sum T_j for power-sum products h (n=3,4), against ||hV||^2,
and of (m-1)^2 T1 <= 2(N+n-m) T2. Uses relative variables through polynomials in z with sum-free h."""
from fractions import Fraction as Fr
from math import factorial as f, prod
from itertools import combinations, product
from exact import mul
def norm(P): return sum(Fr(abs(c)**2)*prod(map(f,m)) for m,c in P.items())
def der(P,b):
    R={}
    for m,c in P.items():
        if all(x>=y for x,y in zip(m,b)):
            for x,y in zip(m,b): c=c*(f(x)//f(x-y))
            k=tuple(x-y for x,y in zip(m,b)); R[k]=R.get(k,0)+c
    return {k:c for k,c in R.items() if c}
def app(P,Q): # P(d)Q
    R={}
    for b,c in P.items():
        for k,d in der(Q,b).items(): R[k]=R.get(k,0)+c*d
    return {k:c for k,c in R.items() if c}
def e(n,i,p=1): return tuple(p if t==i else 0 for t in range(n))
def rel(n,p): # n^p * sum (z_i - mean)^p
    R={}
    for i in range(n):
        lin={e(n,j):(n-1 if j==i else -1) for j in range(n)}; P={(0,)*n:1}
        for _ in range(p): P=mul(P,lin)
        for k,c in P.items(): R[k]=R.get(k,0)+c
    return {k:c for k,c in R.items() if c}
for n in (3,4):
    V={(0,)*n:1}
    for i,j in combinations(range(n),2): V=mul(V,{e(n,i):1,e(n,j):-1})
    N=n*(n-1)//2; ps={p:rel(n,p) for p in range(2,n+1)}
    hs=[(p,ps[p]) for p in ps]+[(p+q,mul(ps[p],ps[q])) for p in ps for q in ps if p<=q and p+q<=5]
    for m,h in hs:
        T=[sum((norm(app(der(h,b),V))/prod(map(f,b)) for b in product(range(j+1),repeat=n) if sum(b)==j),Fr(0)) for j in range(m+1)]
        full=norm(mul(h,V)); assert sum(T)==full and T[0]==0 and (m-1)**2*T[1]<=2*(N+n-m)*T[2]
        print(n,m,'c^2 =',T[1]/full,'s >=',2-float(T[1]/full)**.5, 'bound 1-c^2 >=',float(Fr((m-1)**2,(m-1)**2+2*(N+n-m))))
