"""Uniform patches D with exterior map z=w+sum u_j w^-j (Laurent polynomials, no sampling).
Returns  J = log(2A)+2L+1/2  (inequality (*)) and V = Re E X^2-(E X)^2, X=(conj C(z)-conj C(w))/(z-w).
Q and A are exact for Fraction input; J is a float."""
import math, random, cmath
from fractions import Fraction as F
def mul(a,b):
    r={}
    for i,x in a.items():
        for j,y in b.items(): r[i+j]=r.get(i+j,0)+x*y
    return r
def add(a,b,s=1):
    r=dict(a)
    for j,y in b.items(): r[j]=r.get(j,0)+s*y
    return r
cj=lambda a:{-i:(x.conjugate() if isinstance(x,complex) else x) for i,x in a.items()}
class Patch:
    def __init__(s,u):
        s.z={1:1}
        for j,x in enumerate(u): s.z[-(j+1)]=x
        s.dz={i-1:i*x for i,x in s.z.items()}; s.pw=[{0:1}]
    def zp(s,k):
        while len(s.pw)<=k: s.pw.append(mul(s.pw[-1],s.z))
        return s.pw[k]
    def I(s,f): return sum(x*s.dz.get(-1-i,0) for i,x in f.items())
    def poly(s,f):
        f=dict(f); c={}
        for k in range(max(f),-1,-1):
            c[k]=f.get(k,0)
            if c[k]!=0: f=add(f,{i:c[k]*x for i,x in s.zp(k).items()},-1)
        return c
    def ev(s,c):
        r={}
        for k,x in c.items():
            if x!=0: r=add(r,{i:x*y for i,y in s.zp(k).items()})
        return r
integ=lambda c:{k+1:x*F(1,k+1) if not isinstance(x,complex) else x/(k+1) for k,x in c.items()}
der=lambda c:{k-1:k*x for k,x in c.items() if k>0}
re=lambda x:x.real if isinstance(x,complex) else x
def test(u):
    s=Patch(u); z=s.z; zb=cj(z); a=re(s.I(zb)); m=len(u)
    p=s.poly(zb); P=integ(p); pz=s.ev(p); Pz=s.ev(P); half=F(1,2)
    zb2={i:x/2 for i,x in mul(zb,zb).items()}
    C2=re(s.I(mul(zb2,z))); zp=re(s.I(mul(mul(zb,z),pz))); pp=re(s.I(mul(cj(Pz),pz)))
    A=(C2-2*zp+pp)/a**3
    g=mul(add(zb,pz,-1),s.dz)
    U1=sum(re(x)/(k+1) for k,x in g.items() if k<-1)
    ab=lambda f:sum(f.values())
    c0=2*U1-(abs(ab(z))**2-2*re(ab(Pz)))
    L=(C2-2*re(s.I(mul(zb,Pz)))+c0*a)/2/a**2
    kk=s.poly(cj(Pz)); k1={k:-x for k,x in der(kk).items()}
    R=integ({k:x for k,x in mul(p,p).items()}); PP=integ(P)
    Q=2*re(s.I(mul(cj(Pz),s.ev(k1)))+s.I(mul(cj(s.ev(R)),s.ev(der(p)))))
    B=2*re(s.I(add(mul(zb,cj(Pz)),cj(s.ev(PP)),-1))-pp)
    return math.log(2*A)+2*L+.5,(Q*a*a-B*B)/a**4,A,L
if __name__=="__main__":
    print("ellipse",test([F(3,10)])); print("deltoid type",test([0,F(1,5)])); print(test([0,F(2,5)])); print(test([F(1,5),F(1,5)]))
    random.seed(1); lo=[9,9]; arg=[0,0]
    for _ in range(1200):
        m=random.randint(2,5); u=[complex(random.gauss(0,1),random.gauss(0,1)) for _ in range(m)]
        t=random.uniform(.05,.98)/sum((j+1)*abs(u[j]) for j in range(m)); u=[x*t for x in u]
        r=test(u)
        for i in (0,1):
            if r[i]<lo[i]: lo[i]=r[i]; arg[i]=(u,r)
    print(lo); print(arg)
