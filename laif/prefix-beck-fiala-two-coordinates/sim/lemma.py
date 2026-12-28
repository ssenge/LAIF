# Exact test of the upper-bound induction step, following the case split literally; random part + full grid part.
from fractions import Fraction as F
import random, itertools, sys, time
from collections import Counter
H=F(3,2)
n1=lambda u:abs(u[0])+abs(u[1])
lin=lambda *t:(sum(c*u[0] for c,u in t),sum(c*u[1] for c,u in t))
def dep(a,b,v):
    det=lambda p,q:p[0]*q[1]-p[1]*q[0]
    c=(det(b,v),det(v,a),det(a,b))
    if any(c): return c
    # rank<=1
    L=(a,b,v)
    for i in range(3):
        if L[i]==(0,0): return tuple(int(j==i) for j in range(3))
    i=0 if a[0] else 1
    return (b[i],-a[i],0)
def step(a,b,v):
    L=[a,b,v]; c=dep(a,b,v)
    assert lin(*zip(c,L))==(0,0) and any(c)
    o=sorted(range(3),key=lambda i:-abs(c[i])); m=c[o[0]]
    x=L[o[0]]; r=[]
    for i in o[1:]:
        k=-F(c[i])/m; sg=-1 if k<0 else 1
        r.append((abs(k),(sg*L[i][0],sg*L[i][1])))
    (A,y),(B,z)=r
    assert x==lin((A,y),(B,z)) and 0<=B<=A<=1
    if A+B>=1: return '1',(lin((1,x),(-1,y),(-1,z)),(0,0))
    p=lin((1,x),(-1,y)); assert n1(p)<=1
    bad=[i for i in(0,1) if abs(p[i])+abs(z[i])>H]
    if not bad: return '2ok',(p,z)
    res=None
    for i in bad:   # both choices of the bad coordinate must work
        Y,Z=abs(y[i]),abs(z[i])
        if y[i]*z[i]>=0: t,w='2a',(x,lin((1,y),(-1,z)))
        elif min(Y,Z)>=F(1,2): t,w='2b',(x,lin((1,y),(1,z)))
        elif Z<F(1,2): raise Exception('2c occurs')
        else: t,w='2d',(lin((1,x),(-1,y),(-1,z)),(0,0))
        chk(a,b,v,w); res=(t+('both' if len(bad)>1 else ''),w)
    return res
def chk(a,b,v,w):
    assert n1(w[0])<=1 and n1(w[1])<=1,(a,b,v,w)
    assert all(abs(w[0][i])+abs(w[1][i])<=H for i in(0,1)),(a,b,v,w)
    S={lin((1,a),(s,b),(t,v)) for s in(1,-1) for t in(1,-1)}; S|={(-p[0],-p[1]) for p in S}
    assert all(lin((s,w[0]),(t,w[1])) in S for s in(1,-1) for t in(1,-1))
C=Counter(); mx=Counter()
def test(a,b,v):
    if any(abs(a[i])+abs(b[i])>H for i in(0,1)): return
    t,w=step(a,b,v); chk(a,b,v,w); C[t]+=1
    mx[t]=max(mx[t],max(abs(w[0][i])+abs(w[1][i]) for i in(0,1)))
t0=time.time()
for q in (1,2,3,4):
    G=[(F(i,q),F(j,q)) for i in range(-q,q+1) for j in range(-q,q+1) if abs(i)+abs(j)<=q]
    half=[g for g in G if g>=(0,0)]
    for a,b,v in itertools.product(half,repeat=3): test(a,b,v)
    print('full grid q',q,len(half)**3,dict(C),flush=True)
random.seed(5);N=0
while time.time()-t0<40:
    q=random.choice((5,8,16,97,1000)); T=[]
    for _ in range(3):
        r=random.choice((q,q,q,random.randint(0,q))); i=random.choice((random.randint(0,r),r-random.randint(0,min(r,q//8))))
        u=[i,r-i]; random.random()<.3 and u.reverse()
        T.append((F(random.choice((1,-1))*u[0],q),F(random.choice((1,-1))*u[1],q)))
    test(*T);N+=1
print('random',N,dict(C)); print({k:str(v) for k,v in mx.items()}, {k:float(v) for k,v in mx.items()})
