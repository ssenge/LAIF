"""Theorem R, half-width 0.13: the equations of PROOF_WIDE.md, Sections 2 and 5, against the closed form of the ReLU force."""
from math import atan, atan2, cos, sin, hypot, pi, sqrt
from random import Random
rng=Random(17013)
def force(a,b):
    v=b/abs(b)
    g=abs(atan2((a/v).imag,(a/v).real))
    return (abs(a)*sin(g)*v+(pi-g)*a)/2
def prim(x):
    if x==float("inf"):return pi/4,.5,pi/4
    h=(atan(x)+x/(1+x*x))/2
    return h,x*x/(2*(1+x*x)),atan(x)-h
def ik(x):
    h,g,r=prim(x)
    return (h+r)/2+g,(h-r)/2
def integ(X,Y,l):
    h,g,r=prim(l)
    if l<Y/X:
        _,G,R=prim(Y/X)
        return Y*h,Y*(G-g)+X*(pi/4-R)
    H,G,_=prim(Y/X)
    return Y*H+X*(g-G),X*(pi/4-r)
def un(z): return (z.real+z.imag)/2
def dn(z): return (z.real-z.imag)/2
def side(z): return 1 if dn(z)>0 else -1 if dn(z)<0 else 0
def slope(z):return abs(dn(z))/un(z)
def JL(s,t=1):
    J=L=0
    for z,b in zip(rows,w):
        if side(z)==s:
            h,g,r=prim(min(t,slope(z)))
            J+=b*(abs(dn(z))*h-un(z)*g)
            L+=b*(abs(dn(z))*g-un(z)*r)
    return J,L
err={}
def test(key,x,y):
    err[key]=max(err.get(key,0),abs(x-y))
    assert abs(x-y)<1.e-12,(key,x,y)
def check(key,slack):
    err[key]=min(err.get(key,1.e6),slack)
    assert slack>=-1.e-12
h=pi/8+.25
o=h+pi/4
for sample in range(1000):
    rows=[complex(rng.uniform(.1,2),rng.uniform(.1,2)) for _ in range(8)]
    rows[:2]=[complex(1,rng.uniform(.1,.99)),complex(1,rng.uniform(1.01,2))]
    w=[rng.random()**2 for _ in rows]
    w=[a/sum(w) for a in w]
    A,P=1-sum(b*z.real for z,b in zip(rows,w)),1-sum(b*z.imag for z,b in zip(rows,w))
    H={s:sum(JL(s)) for s in [-1,1]}
    U,V=o*A-H[-1],h*P-H[1]
    T=H.copy()
    dP,dA=-h*P,-o*A
    vel=0j
    for z,b in zip(rows+[1+1j,.32+1.5j,1.5+.32j],w+[0]*3):
        F=force(.5+.5j,z)+force(.5-.5j,z)-sum(c*(force(a,z)+force(a.conjugate(),z))/2 for a,c in zip(rows,w))
        vel+=b*F
        l=z.imag/z.real
        Y,X=integ(1,1,l)
        X+=pi*A/4
        for a,c in zip(rows,w):
            y,x=integ(a.real,a.imag,l)
            Y-=c*y
            X-=c*x
        test('1',complex(X,Y),F)
        s=side(z)
        i,k=ik(slope(z))
        J,L=JL(s,slope(z))
        dx,dy=U,V
        if s:
            T[s]-=b*(J+L)
            T[-s]+=b*(J-L)
        if s>0:
            dx+=P*k-J+L
            dy+=-P*i+J+L
            dP+=b*i*P
            dA-=b*k*P
        if s<0:
            dx+=-A*i+J+L
            dy+=A*k-J+L
            dA+=b*i*A
            dP-=b*k*A
        test('2',complex(dx,dy),F)
    test('3',complex(dA+T[-1],dP+T[1]),-vel)
    check('3.T',min(min(T.values()),sum(H.values())-sum(T.values())))
    q=max(map(slope,rows))
    for s in (-1,1):
        J,L=JL(s)
        check('4.L',q*J/3-L)
    check('4.H2',(1+q/3)*sum(b*dn(a)**2 for a,b in zip(rows,w))/(2*min(map(un,rows)))-sum(H.values()))
    check('4.H1',(1+q/3)*q*sum(b*abs(dn(a)) for a,b in zip(rows,w))/2-sum(H.values()))

# Independent projection by solving the four Gram equations. For a test g,
# A_g^* A_e h integrates xx^T h on the intersection of two semicircles.
def gate(g,e,h):
    a,b=sorted([atan2(v.imag,v.real) for v in (g,e)])
    lo,hi=b-pi/2,a+pi/2
    return (hi-lo)*h/2+complex(sin(2*hi)-sin(2*lo),cos(2*lo)-cos(2*hi))*h.conjugate()/4
def solve(z):
    # diagonalize the block matrix with sum/difference
    a,b=force(z,1),force(z,1j)
    def inv(s,v):
        d=pi/2+s*pi/4
        return (d*v-s*.5j*v.conjugate())/(d*d-.25)
    u,v=inv(1,a+b),inv(-1,a-b)
    return (u+v)/2,(u-v)/2
for s in (-1,1):
    for same in (True,False):
        for j in range(1000):
            p,t,a=rng.random()*.241,rng.random()*.241,1+3*rng.random()
            if j==0:p=t=.241
            z=a*(complex(1,s*p) if same else complex(s*p,1))
            v=complex(1,s*t)
            for source,active in [(z,True),(z.conjugate() if same else -z.conjugate(),False)]:
                u1,u2=solve(source)
                G=gate(v,1,u1)+gate(v,1j,u2)-force(source,v)
                if not active:
                    test('21.opposite',G,0)
                    continue
                rho=pi/4 if s==1 else 3*pi/4
                delta=rho*rho-.25
                h,g,r=prim(p)
                m,y=2*a*(p*h-g),2*a*(p*g-r)
                c,d=rho*m-y/2,rho*y-m/2
                if not same:c,d=d,c
                h,g,r=prim(t)
                N,B=-(c*h+d*g)/delta,-(c*g+d*r)/delta
                if same:
                    h,g,r=prim(min(t,p))
                    N+=2*a*(p*h-g)
                    B+=2*a*(p*g-r)
                test('21.same' if same else '21.other',G,complex(B,-s*N))
                check('20.N',N)
                check('20.long',N/2-abs(B))
for name in sorted(err):print(name,format(err[name],'.10g'))
