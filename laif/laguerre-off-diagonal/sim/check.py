# exact tests: sign of (-1)^m P^(2m)(s), identity (1), the positive formula, and a violation beyond mesh/4
from fractions import Fraction as F
import random
from math import factorial as f, prod as mp
random.seed(1)
def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def prod(L):
    r=[F(1)]
    for a in L: r=mul(r,a)
    return r
def ev(p,x):
    r=F(0)
    for c in reversed(p): r=r*x+c
    return r
def derivs(d2,s,n):            # [(-1)^m P^(2m)(s)], m=1..n, P(t)=prod(d2_k-t^2), from the Taylor shift
    p=prod([[y,F(0),F(-1)] for y in d2]); out=[]
    for m in range(1,n+1):
        for _ in range(2): p=[i*c for i,c in enumerate(p)][1:]
        out.append((-1)**m*ev(p,s))
    return out
# b_k of z/sin z: series inversion of sin z / z
K=14; sn=[F((-1)**k,f(2*k+1)) for k in range(K)]; b=[F(1)]
for k in range(1,K): b.append(-sum(sn[i]*b[k-i] for i in range(1,k+1)))
assert b[1]==F(1,6) and b[2]==F(7,360) and all(c>0 for c in b)
for trial in range(300):
    n=random.randint(1,10); z=[F(random.randint(-40,0),8)]
    for _ in range(n-1): z.append(z[-1]+1+random.choice([F(0),F(0),F(random.randint(0,12),8)]))
    x=random.choice([random.choice(z),F(random.randint(-60,60),16)]); s=random.choice([F(1,4),F(1,5),F(1,16)])
    d=derivs([(x-y)**2 for y in z],s,n); assert all(v>0 for v in d)
    a=[y-2*s for y in z]; p=lambda u: mp([u-y for y in z],start=F(1))
    A=lambda u: p(u+2*s)
    dA=[mp([a[j]-a[l] for l in range(n) if l!=j],start=F(1)) for j in range(n)]
    c=[-A(a[j]-4*s)/dA[j] for j in range(n)]; assert min(c)>=0 and sum(c)==4*s*n
    pr=lambda j,u: mp([u-a[l] for l in range(n) if l!=j],start=F(1))
    P=lambda t: p(x+t)*p(x-t); w=F(random.randint(1,30),7)
    assert P(w+2*s)-P(w-2*s)==-2*w*sum(c[j]*pr(j,x+w)*pr(j,x-w) for j in range(n))
    S=[F(0)]*n
    for j in range(n):
        q=prod([[(a[l]-x)**2,F(1)] for l in range(n) if l!=j])
        for i,v in enumerate(q): S[i]+=c[j]*v
    for m in range(1,n+1):
        assert d[m-1]==sum(b[k]*s**(2*k)*f(2*m+2*k-1)*S[m+k-1] for k in range(n-m+1))/(2*s)
print('300 random polynomials: signs, identity (1) and the positive formula hold exactly')
N=60; d2=[F(k*k) for k in range(-N,N+1)]
print('121 zeros, x = 0, s = 0.26, m = 1..3, sign:',['-' if v<0 else '+' for v in derivs(d2,F(26,100),3)])
