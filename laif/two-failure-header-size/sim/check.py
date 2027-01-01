"""Route sets, padding, Proposition C scheme, bit formulas, counting, fixed-count run of upper.py."""
import sys, random, itertools as I
from math import comb
sys.dont_write_bytecode=True
import upper
from lower import Gl
def reach(A,x):
    S={x};q=[x]
    for z in q:
        for a,b in A:
            if a==z and b not in S:S.add(b);q.append(b)
    return S
def routes(A):
    def f(x): return [('t',)] if x=='t' else [(x,)+w for a,b in A if a==x and b!='s' for w in f(b)]
    return f('u')
def name(w,l):
    v=lambda j:'t' if j==l else 'v%d'%j
    return (w[1], next(i for i in range(1,l+1) if v(i) in w))
def chk(l,pad):
    G=set(Gl(l))|{('z%d'%i,'s') for i in range(pad)}; n=len({x for e in G for x in e})
    nx=lambda j:'a%d'%(j+1) if j+1<l else 't'; v=lambda j:'t' if j==l else 'v%d'%j
    assert n==3*l+1+pad and len(routes(G))==2*l and {name(w,l) for w in routes(G)}==set(I.product('pq',range(1,l+1)))
    fam={}
    for x,y in ('pq','qp'):
        fam[((y,'v1'),('b1',nx(1)))]={(x,1)}; fam[((y,'b1'),(v(l-1),'t'))]={(x,l)}
    for j in range(2,l): fam[((v(j-1),v(j)),('b%d'%j,nx(j)))]={('p',j),('q',j)}
    for F,W in fam.items():
        assert set(F)<=G; A=G-set(F); R=routes(A)
        assert {name(w,l) for w in R}==W and not any(a in w for a,_ in F for w in R)
        assert all('t' in reach(A,x) for x in reach(A,'s'))
    assert sum(map(len,fam.values()))==len(set().union(*fam.values())) and len(fam)==l+2==(n+5)//3
def propC(l):
    G=Gl(l); ro={name(w,l):dict(zip(w,w[1:])) for w in routes(G)}
    vals=[('p',1),('q',1),('p',l),('q',l)]+[('p',j) for j in range(2,l)]; assert len(set(vals))==l+2
    cnt=0
    for r in range(3):
        for F in I.combinations(sorted(G),r):
            A=G-set(F)
            if not all('t' in reach(A,x) for x in reach(A,'s')): continue
            cnt+=1; x='s'; b=vals[0]; steps=0
            while x!='t':
                steps+=1; assert steps<9*l*l+50,(l,F)
                if x=='s': x='u'; continue
                y=ro[b][x]
                if (x,y) not in F: x=y; continue
                if (x,'s') not in F: x='s'; b=vals[(vals.index(b)+1)%len(vals)]; continue
                left=[c for a,c in A if a==x]; assert len(left)==1; y=left[0]
                b=(y,1) if x=='u' else ('p',1) if y[0]=='v' else ('p',l); x=y
    return cnt
for l in range(2,13):
    for pad in range(3): chk(l,pad)
print('Theorem A ok, n=7..39'); print('Prop C valid sets', [propC(l) for l in range(2,8)])
bits=lambda N:(N-1).bit_length()
def q(r):
    if r<2:return 0
    return next(k for k in range(1,99) if comb(k-1,-(-k//2))>=r)
print('q',[q(r) for r in range(1,12)]); assert all(q(r)<=r+1 for r in range(4,3000))
lo=lambda n:(n+5)//3; lo0=lambda n:n//3; up0=lambda n:1+2*(2*(n-1)//3); up=lambda n:n+4
M=20000; P=[2**k for k in range(2,20)]
assert all((up(n)<up0(n))==(n==16 or n>=18) for n in range(2,M))
for n in range(9,M): assert bits(lo(n))-bits(lo0(n))==int(any(3*p-2<=n<=3*p+2 for p in P))
for n in range(2,M):
    m=min(up(n),up0(n)); assert bits(up0(n))-bits(m)==int(any(3*p//4+1<=n<=p-4 for p in P)),n
    if n>=7: assert bits(up0(n))-bits(lo(n))<=2 and bits(up(n))-bits(lo(n))<=2
def rng(f,a,b):
    o=[]
    for n in range(a,b):
        if f(n):
            if o and o[-1][1]==n-1:o[-1][1]=n
            else:o.append([n,n])
    return o
new=lambda n:bits(min(up(n),up0(n)))-bits(lo(n)); old=lambda n:bits(up0(n))-bits(lo0(n))
for g in range(5): print('gap',g,'new',rng(lambda n:new(n)==g,9,201),'old',rng(lambda n:old(n)==g,9,201))
print('lower +1',rng(lambda n:bits(lo(n))>bits(lo0(n)),9,201),'upper -1',rng(lambda n:bits(up0(n))>bits(min(up(n),up0(n))),9,201))
for n in (7,9,10,13,16,17,18,25,28,50,60,100,124,200): print(n,lo0(n),lo(n),up0(n),up(n),'bits',bits(lo0(n)),bits(lo(n)),bits(up0(n)),bits(min(up(n),up0(n))))
# fixed-count runs of the scheme of Theorem B
r=random.Random(1); st={}; N=0; arcs=[(a,b) for a in range(3) for b in range(4) if a!=b]
for mask in range(1<<9):
    A=frozenset(e for i,e in enumerate(arcs) if mask>>i&1)
    if 3 in upper.closure(upper.fwd(A),0): assert upper.run(A,0,3,r,'x',st) is None; N+=1
print('ex4',N,st)
r=random.Random(2027); st={}; N=0; ns=[]
while N<1500:
    A,s,t=upper.chain(r)
    if t not in upper.closure(upper.fwd(A),s): continue
    assert upper.run(A,s,t,r,'chain',st) is None; N+=1; ns.append(len({x for e in A for x in e}))
print('chain',N,min(ns),max(ns),st)
