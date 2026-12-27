"""Exact check of the lower bound on gamma*. Data: P(u)=sum P_k u^k (k>=1), phi(c,d) odd in d.
Computes N=int phi^2, A=int|grad phi|^2, B=int V phi^2 over d>0 against the standard Gaussian,
V(u)=2P''+2P'^2-uP', u=c-d. Every integral is a+b/sqrt(2 pi) with a,b rational."""
import json,sys
from fractions import Fraction as F
from math import isqrt
C=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'lower_cert.json'))
P=[F(0)]+[F(x) for x in C['P']]; phi={(m,n):F(c) for m,n,c in C['phi']}
assert all(n%2==1 for m,n in phi)
def mul(a,b):
    r={}
    for (i,j),x in a.items():
        for (k,l),y in b.items(): r[i+k,j+l]=r.get((i+k,j+l),0)+x*y
    return r
def add(*t):
    r={}
    for s,a in t:
        for k,x in a.items(): r[k]=r.get(k,0)+s*x
    return r
def upoly(q):
    r={};pw={(0,0):F(1)};u={(1,0):F(1),(0,1):F(-1)}
    for x in q: r=add((1,r),(x,pw)); pw=mul(pw,u)
    return r
def df(n): return 1 if n<=0 else n*df(n-2)
def integ(a):   # returns (rational, coefficient of 1/sqrt(2pi))
    R=S=F(0)
    for (i,j),x in a.items():
        if i%2: continue
        g=x*df(i-1)
        if j%2==0: R+=g*df(j-1)/2
        else: S+=g*df(j-1)          # int_0^inf d^j e^{-d^2/2} = (j-1)!!, j odd
    return R,S
d1=[k*P[k] for k in range(1,len(P))]; d2=[k*d1[k] for k in range(1,len(d1))]
P1,P2=upoly(d1),upoly(d2);u=upoly([F(0),F(1)])
V=add((2,P2),(2,mul(P1,P1)),(-1,mul(u,P1)))
phi2=mul(phi,phi)
pc={(i-1,j):i*x for (i,j),x in phi.items() if i};pd={(i,j-1):j*x for (i,j),x in phi.items()}
N,A,B=integ(phi2),integ(add((1,mul(pc,pc)),(1,mul(pd,pd)))),integ(mul(V,phi2))
# rational enclosure of 1/sqrt(2 pi) from 3.14159265358979 < pi < 3.14159265358980
q=10**30
def isq(x): return F(isqrt(x.numerator*q*q//x.denominator),q)
w=(isq(1/(2*F(314159265358980,10**14))),isq(1/(2*F(314159265358979,10**14)))+F(1,q))
def val(t): a,b=t; e=(a+b*w[0],a+b*w[1]); return min(e),max(e)
def comb(*t): return sum(s*x[0] for s,x in t),sum(s*x[1] for s,x in t)
g=F(sys.argv[2]) if len(sys.argv)>2 else F(58018,100000)
# if gamma*<=g then 5-7g <= 5-7gamma* <= A/N+(2gamma*-1)B/N ; gamma* >= (5N-A+B)/(7N+2B)
num=comb((5,N),(-1,A),(1,B)); den=comb((7,N),(2,B))
nl,nh=val(num);dl,dh=val(den);Nl,_=val(N)
assert Nl>0 and dl>0 and nl>0
print('A/N ~',float(val(A)[0]/Nl),' B/N ~',float(val(B)[0]/Nl))
print('gamma* >=',float(nl/dh)); assert nl/dh>g; print('verified: gamma* >',g)
