"""Exact checks for RESULT.md (integers and fractions only). Run time about 1 minute."""
import random, time
from math import gcd, factorial, prod
from fractions import Fraction as Fr
from lib import pi, rot, lap
from explore_lib import strong, step, period
def orient(out, sides=None):                      # complete (bipartite) orientation?
    n=len(out)
    for u in range(n):
        for w in range(u):
            adj=(sides is None) or sides[u]!=sides[w]
            assert (w in out[u])+(u in out[w])==int(adj)
def kstar(out): p=pi(out); return max(p)//gcd(*p)
# Theorem A: tournaments
for n in range(4,26):
    k=1 if n%2==0 else 2; q=n-k; d=(q-1)//2; o=rot(q,k); orient(o); assert strong(o)
    N=((d+1)**q+d**q)//q**2; assert N*q*q==(d+1)**q+d**q and pi(rot(q,0))==[N]*q
    p=pi(o); assert gcd(*p)==1 and p[-1]==N
    low=(q-1)*N if k==1 else q*q*N
    assert low<=max(p) and max(p)*2**(n-1)<=n**(n-1)
    if n<=7: assert period(tuple([0]*(q-1)+[2000]+[0]*k),o)==max(p)        # vertex q-1 has the largest count
# Theorem B1: K_{A,A}, A=2d
def bip(a):
    d=(a+1)//2; L=range(a); R=range(a,2*a); x=2*a; y=x+1
    o=[{a+(i+j)%a for j in range(d)} for i in L]; o+=[{i for i in L if r not in o[i]} for r in R]
    base=[set(s) for s in o]
    o+=[set(L)-{0}|{y}, set(R)-{a}]; o[0].add(x); o[a].add(y)
    return d,base,o,[0]*a+[1]*a+[1,0]
for a in range(3,16,2):
    d,base,o,sd=bip(a); orient(o,sd); assert strong(o)
    Na=(d**a+(d-1)**a)//a**2; assert Na*a*a==d**a+(d-1)**a
    pb=pi(base); rho=a*Na*Na; assert pb==[rho*(d-1)]*a+[rho*d]*a
    p=pi(o); g=gcd(*p); Q=2*(4*d*d-5*d+2)
    assert p[-1]-p[-2]==Q*Na*Na and Q%g==0
    assert max(p)>=(a-1)**2*rho*d and max(p)*(2*a+1)**(2*a+1)<=(a+1)**(4*a+2)
    print('K_%d,%d'%(a+1,a+1),'torsion',g,'k*/(A!)^2 %.3g'%(max(p)//g/factorial(a+1)**2),'k*/(A/2)^(2A-1) %.3g'%(max(p)//g/((a+1)/2)**(2*a+1)))
# Theorem B2: strong orientation of K_{a,b} for all 2 <= a <= b
for a in range(2,10):
    for b in range(a,10):
        # x_i = i-1, y_i = a+i-1, the b-a+1 vertices z from 2a-1 on
        o=[[] for _ in range(a+b)]
        for i in range(1,a):
            into=[i]+list(range(i+2,a+1))
            for k in range(1,a+1):
                if k in into: o[k-1].append(a+i-1)
                else: o[a+i-1].append(k-1)
        for z in range(2*a-1,a+b):
            o[z].append(0)
            for k in range(2,a+1): o[k-1].append(z)
        assert sum(map(len,o))==a*b and strong(o)
        p=pi(o); g=0
        for v in p: g=gcd(g,v)
        assert (max(p)//g)*factorial(b-a)>=factorial(a-1)*factorial(b-1)
# Theorem B3: a fixed
def star(m):
    a=len(m); cls=[i for i in range(a) for _ in range((a-1)*m[i])]
    o=[{a+k for k,c in enumerate(cls) if c==i} for i in range(a)]+[set(range(a))-{c} for c in cls]
    return o,len(cls)
for m in ((7,1),(20,1),(3,2,1),(5,4,1),(9,7,1),(3,4,5,1),(5,7,6,1)):
    o,b=star(m); a=len(m); orient(o,[0]*a+[1]*b); assert strong(o)
    p=pi(o); g=gcd(*p[:a]); assert [x//g for x in p[:a]]==[prod(m)//x for x in m] and kstar(o)>=prod(m)
    if prod(m)<100: assert period(tuple([0]*(a-1)+[3000]+[0]*b),o)%prod(m)==0
# Theorem C: c_0 chips on v, period exactly k*
random.seed(4); t0=time.time(); cnt=0
while time.time()-t0<25:
    n=random.choice([2,3,4,5,6]); pr=random.choice([.3,.5,.7])
    o=[{w for w in range(n) if w!=u and random.random()<pr} for u in range(n)]
    if min(map(len,o))==0 or not strong(o): continue
    p=pi(o); ks=max(p)//gcd(*p)
    if ks>5000: continue
    v=p.index(max(p)); V=[w for w in range(n) if w!=v]; L=lap(o); D=[len(s) for s in o]
    M=[[Fr(L[x][w]) for x in V]+[Fr(1)] for w in V]                        # h L_v = 1
    for c in range(len(V)):
        q=next(i for i in range(c,len(V)) if M[i][c]); M[c],M[q]=M[q],M[c]; z=M[c][c]; M[c]=[t/z for t in M[c]]
        for i in range(len(V)):
            if i!=c: z=M[i][c]; M[i]=[s-z*t for s,t in zip(M[i],M[c])]
    h={w:M[i][-1] for i,w in enumerate(V)}; assert min(h.values())>0
    Delta=max(D[w]+sum(w in s for s in o) for w in range(n))
    c0=D[v]+sum(Delta*h[x]+1 for x in V if v in o[x]); c0=-(-c0.numerator//c0.denominator)
    P=prod(D[w] for w in V); assert c0<=Delta*n*n*P
    s=tuple(c0 if w==v else 0 for w in range(n)); assert period(s,o)==ks
    u=[0]*n
    for t in range(1,3*ks+50 if ks<500 else 200):
        assert s[v]>=D[v]
        u=[u[w]+(s[w]>=D[w]) for w in range(n)]; s=step(s,o,D)
        for w in V: e=Fr(t*p[w],p[v])-u[w]; assert 0<=e<=Delta*h[w]+1
    cnt+=1
print('Theorem C on',cnt,'strongly connected digraphs')
# B1, Step 2: pi_x = rho e_2, pi_y = -rho e_1 (floating point, relative error 1e-9)
import cmath
from math import lcm
for a in range(3,16,2):
    d,base,o,_=bip(a); p=pi(o); rho=pi(base)[a]//d; sg=0
    for j in range(1,a): y=cmath.exp(2j*cmath.pi*j/a); sg+=(1/(d*(d-1)+y/(1+y)**2)).real
    e2=d*a*sg/2+2*(d-1)**2; e1=(-1-d*a*a*sg/2)/a-(2*d*d-1)
    assert abs(rho*e2/p[-2]-1)<1e-9 and abs(-rho*e1/p[-1]-1)<1e-9
# B3(iii)
for _ in range(1500):
    a=random.choice([2,3,4]); b=random.randint(a,9); o=[set() for _ in range(a+b)]
    for i in range(a):
        for r in range(a,a+b): (o[i].add(r) if random.random()<.5 else o[r].add(i))
    if min(map(len,o)) and strong(o): assert kstar(o)<=a*lcm(*range(1,a+1))**a*b**(a-1)
print('all checks passed')
