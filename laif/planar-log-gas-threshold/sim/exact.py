"""Exact rational values at even a=2k.
(A) n=3 on S^3, V=u^3-v^3: den=<|V|^a>, num2=<|2uv|^2|V|^a>, num3=<|u^3+v^3|^2|V|^a>, e3=2<9(|u|^4+|v|^4)|V|^a>.
    failure by p2 iff 8 den<(kappa+3) num2, kappa=4+3a ; by h3 iff e3<(kappa+8) num3.
(B) general n: E|p2_rel|^2 for |V|^a Gaussian; failure by p2 iff E|p2|^2 (kappa+3) > 2 kappa(kappa+2)."""
from fractions import Fraction as Fr
from math import factorial as f, comb
from collections import defaultdict
from itertools import combinations
import math
def nrm(P): # S^3 average of |P|^2, homogeneous P={(i,j):c}
    return sum(Fr(c*c*f(i)*f(j),f(i+j+1)) for (i,j),c in P.items())
def mul(P,Q):
    R=defaultdict(int)
    for m,c in P.items():
        for q,d in Q.items(): R[tuple(x+y for x,y in zip(m,q))]+=c*d
    return {m:c for m,c in R.items() if c}
def n3(k):
    V={(3*i,3*(k-i)):(-1)**(k-i)*comb(k,i) for i in range(k+1)}
    return nrm(V),4*nrm(mul(V,{(1,1):1})),nrm(mul(V,{(3,0):1,(0,3):1})),18*(nrm(mul(V,{(2,0):1}))+nrm(mul(V,{(0,2):1})))
def B(n,k):
    P={(0,)*n:1}
    e=lambda i,p=1:tuple(p if t==i else 0 for t in range(n))
    for _ in range(k):
        for i,j in combinations(range(n),2): P=mul(P,{e(i):1,e(j):-1})
    g=lambda P:sum(c*c*math.prod(map(f,m)) for m,c in P.items())
    al=Fr(g(mul(P,{e(i,2):1 for i in range(n)})),g(P))-2
    K=2*n-2+k*n*(n-1); return al,al*(K+3)/(2*K*(K+2))
if __name__=="__main__":
    T={2*k:n3(k) for k in range(0,8)}
    for a,(d,x,y,e) in T.items():
        K=4+3*a; print(a,d,x,'p2 ratio',float((K+3)*x/8/d),'p3 ratio',float((K+8)*y/e))
    for n,ks in [(2,(1,2,3)),(3,(1,2,3,4)),(4,(1,2,3,4)),(5,(1,2,3)),(6,(1,2))]:
        for k in ks: print('n',n,'a',2*k,*map(float,B(n,k)),B(n,k)[0],flush=True)
