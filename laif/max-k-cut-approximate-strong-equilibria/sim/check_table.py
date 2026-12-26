"""Exact check of the coefficient table in PROOF.md, Theorem 1, for k=3,4,5 and of the final inequality,
and of the tight 9-vertex instance (all 3^9 colourings)."""
import itertools
from fractions import Fraction as F
def kind(a,b):
    (i,j),(p,q)=a,b
    if i==j and p==q: return None if i==p else "a2"
    if i==j: a,b=b,a;(i,j),(p,q)=a,b
    if p==q: return "a0" if p==i else "a1" if p==j else "a3"
    if a==b: return None
    if i==p: return "b4"
    if j==q: return "b7"
    if j==p and q==i: return "b5"
    if j==p or q==i: return "b6"
    return "b8"
for k in (3,4,5):
    T=[(i,j) for i in range(k) for j in range(k)];tab={}
    for a,b in itertools.combinations(T,2):
        kd=kind(a,b)
        if kd is None: assert a==b or (a[0]==a[1] and b[0]==b[1]);continue
        cut0=a[0]!=b[0];D=(a[1]!=b[1])-cut0;E=F(0);inj=list(itertools.permutations(range(k),k-1))
        for c in range(k):
            rest=[x for x in range(k) if x!=c];tot=0
            for t in inj:
                tau=dict(zip(rest,t))
                f=lambda v:v[0] if v[0]==v[1] else c if v[1]==c else tau[v[1]] if v[0]==c else v[0]
                tot+=(f(a)!=f(b))-cut0
            E+=F(tot,len(inj))
        m=(a[0]!=a[1])+(b[0]!=b[1])
        row=(D,E,m*D,m*cut0)       # D-change, W-change, contribution to G and U
        assert tab.setdefault(kd,row)==row
        assert k*D+k*E>=2*k*row[2]-row[3]
    print("k",k,{x:(str(y[0]),str(y[1]),y[2],y[3],"slack "+str(k*y[0]+k*y[1]-2*k*y[2]+y[3])) for x,y in sorted(tab.items())})
T=[(i,j) for i in range(3) for j in range(3)];w={"a1":1,"a2":1,"a3":2,"b4":2,"b5":1,"b6":1}
W=[[0 if a==b else w.get(kind(a,b),0) for b in T] for a in T]
cut=lambda c:sum(W[x][y] for x in range(9) for y in range(x) if c[x]!=c[y])
s=[t[0] for t in T];d=[t[1] for t in T]
print("cut(s)",cut(s),"max",max(cut(c) for c in itertools.product(range(3),repeat=9)),"cut(d)",cut(d))
pay=lambda c,x:sum(W[x][y] for y in range(9) if c[x]!=c[y])
print("movers",[(pay(s,x),pay(d,x)) for x in range(9) if s[x]!=d[x]])
