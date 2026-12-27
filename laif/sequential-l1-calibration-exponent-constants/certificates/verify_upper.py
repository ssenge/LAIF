"""Exact check of the upper-bound certificate (kappa=4).
Data (rationals): beta,s; Bernstein coefficients (degree 2 per piece, continuous) of f on NF equal pieces of [s,1/2]
and of P on NP equal pieces of [s,beta]. f is even about 1/2 and f=f(s)(x/s)^3 on [0,s].
Checks, with F=int f, H=4F-xf, e=1-s, z=beta-r:
 (a) f>0 and total mass 1;  (b) P>=0, P(beta)=0;  (c) 3f-xf'>=0 on [s,e];
 (d) f(s)(r-beta s)-P(r)>=0 on [s,beta];
 (e) f*J=beta H f - z x f H' + x f'(zH+P) + f(P-rP') >=0 for s<=x<=e, x<=r<=beta;
 (g) 3e/(1-e)*(r f(e)-beta e f(e)-zH(e)-P)+beta e f(e)+beta H(e)+P-rP'-4 beta e f(e)>=0 for e<=r<=beta.
Polynomials are handled exactly; positivity on a box by tensor Bernstein coefficients with bisection."""
import json,sys
from fractions import Fraction as Fr
from math import comb
C=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'upper_cert.json'))
be,s=Fr(C['beta']),Fr(C['s']);fc=[Fr(x) for x in C['f']];pc=[Fr(x) for x in C['P']]
NF,NP=(len(fc)-1)//2,(len(pc)-1)//2;h=(Fr(1,2)-s)/NF;k=(be-s)/NP;e=1-s
def add(a,b,t=1): n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+t*(b[i] if i<len(b) else 0) for i in range(n)]
def mul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def sc(a,t): return [t*x for x in a]
def der(a): return [i*a[i] for i in range(1,len(a))] or [Fr(0)]
def ev(a,x):
    v=Fr(0)
    for c in reversed(a): v=v*x+c
    return v
def quad(b,lo,w): # Bernstein coeffs -> monomials in x
    t=[-lo/w,1/w];o=add([Fr(1)],t,-1)
    return add(add(sc(mul(o,o),b[0]),sc(mul(o,t),2*b[1])),sc(mul(t,t),b[2]))
def integral(a,lo,c0): q=[Fr(0)]+[a[i]/(i+1) for i in range(len(a))]; q[0]=c0-ev(q,lo); return q
def refl(a): # a(1-x)
    r=[Fr(0)]
    for c in reversed(a): r=add(mul(r,[Fr(1),Fr(-1)]),[c])
    return r
pieces=[];c0=fc[0]*s/4
for i in range(NF):
    lo=s+i*h;f=quad(fc[2*i:2*i+3],lo,h);Fp=integral(f,lo,c0);c0=ev(Fp,lo+h);pieces.append((lo,lo+h,f,Fp))
assert 2*c0==1,('mass',2*c0)
pieces+=[(1-b,1-a,refl(f),add([Fr(1)],refl(Fp),-1)) for a,b,f,Fp in reversed(pieces)]
Pp=[(s+i*k,s+(i+1)*k,quad(pc[2*i:2*i+3],s+i*k,k)) for i in range(NP)]
# 2-variable polynomials: list over x-degree of lists over r-degree
def bern1(a,lo,hi,n): # coefficients of a on [lo,hi] in Bernstein basis of degree n
    t=[Fr(0)];w=[lo,hi-lo]
    for c in reversed(a): t=add(mul(t,w),[c])
    t=t+[Fr(0)]*(n+1-len(t))
    return [sum(Fr(comb(i,j),comb(n,j))*t[j] for j in range(i+1)) for i in range(n+1)]
def minb1(a,lo,hi,d=0):
    b=bern1(a,lo,hi,len(a)-1)
    if min(b)>=0: return min(b)
    assert min(b[0],b[-1])>=0 and d<14,('fail1',float(lo),float(hi))
    m=(lo+hi)/2; return min(minb1(a,lo,m,d+1),minb1(a,m,hi,d+1))
boxes=0
def tens(T,x0,x1,r0,r1):
    nx=max(len(a) for a,_ in T)-1;nr=max(len(b) for _,b in T)-1
    M=[[Fr(0)]*(nr+1) for _ in range(nx+1)]
    for a,b in T:
        A=bern1(a,x0,x1,nx);B=bern1(b,r0,r1,nr)
        for i in range(nx+1):
            for j in range(nr+1): M[i][j]+=A[i]*B[j]
    return min(map(min,M))
def shear(T): # substitute r=x+v; list of (xpoly, vpoly)
    n=max(len(b) for _,b in T);R=[]
    for l in range(n): # coefficient of v^l
        q=[Fr(0)]
        for a,b in T:
            for j in range(l,len(b)): q=add(q,mul(a,[Fr(0)]*(j-l)+[comb(j,l)*b[j]]))
        R.append((q,[Fr(0)]*l+[Fr(1)]))
    return R
def minb2(T,x0,x1,r0,r1,d=0,S=None):
    """T: list of (xpoly,rpoly), the sum of products. Domain: the box intersected with x<=r.
    A box that meets the diagonal is enclosed in x0<=x<=x1, 0<=r-x<=r1-x0 and tested in (x,r-x)."""
    global boxes
    if x0>=r1: return None
    boxes+=1
    if x1<=r0: m=tens(T,x0,x1,r0,r1)
    else:
        S=S or shear(T);m=tens(S,x0,x1,Fr(0),r1-x0)
    if m>=0: return m
    assert d<20,('fail2',float(x0),float(r0),float(m))
    if d%2==0: q=(x0+x1)/2;L=[minb2(T,x0,q,r0,r1,d+1,S),minb2(T,q,x1,r0,r1,d+1,S)]
    else: q=(r0+r1)/2;L=[minb2(T,x0,x1,r0,q,d+1,S),minb2(T,x0,x1,q,r1,d+1,S)]
    L=[v for v in L if v is not None]; return min(L) if L else None
X=[Fr(0),Fr(1)];one=[Fr(1)];z=[be,Fr(-1)]
assert min(fc)>0;assert min(pc)>=0 and pc[-1]==0
m_c=m_e=10
for a,b,f,Fp in pieces:
    H=add(sc(Fp,4),mul(X,f),-1);H1=add(sc(f,3),mul(X,der(f)),-1);m_c=min(m_c,minb1(H1,a,b));xf1=mul(X,der(f))
    for r0,r1,P in Pp:
        T=[(sc(mul(H,f),be),one),(sc(mul(mul(X,f),H1),-1),z),(mul(xf1,H),z),(xf1,P),(f,add(P,mul(X,der(P)),-1))]
        v=minb2(T,a,b,r0,r1)
        if v is not None:m_e=min(m_e,v)
fe=fc[0];He=4*(1-s*fe/4)-e*fe;m_d=m_g=10
for r0,r1,P in Pp:
    m_d=min(m_d,minb1(add([-be*s*fe,fe],P,-1),r0,r1))
    if r1>e:
        G=add([-be*e*fe-be*He,fe+He],P,-1);G=sc(G,3*e/(1-e));G=add(G,[be*e*fe+be*He-4*be*e*fe]);G=add(G,add(P,mul(X,der(P)),-1))
        m_g=min(m_g,minb1(G,max(r0,e),r1))
print('Bernstein minima: (c) %.2e (d) %.2e (e) %.2e (g) %.2e; boxes %d'%(m_c,m_d,m_e,m_g,boxes))
g=2/(2+2*be-Fr(1,4));print('verified: beta =',be,' gamma* <=',g,'=',float(g))
