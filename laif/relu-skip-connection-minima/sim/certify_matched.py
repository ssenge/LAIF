"""Finite rational inequalities for PROOF_MATCHED.md. Standard library only."""
from fractions import Fraction as F
from math import isqrt, comb
if not __debug__:
    raise RuntimeError("Enable assertions to run the certificate")

def spectrum(k=11):
    g=F(571,1000)
    vmax=F(975,10000)**2
    # Lower bounds rounded down to six places.
    def down(x):
        assert isinstance(x,F)
        return F(int(10**6*x),10**6)
    def root(x):
        assert isinstance(x,F)
        return F(isqrt(int(10**12*x))+1,10**6)
    for i in range(0,5400,5):
        l,h=F(i,10000),F(i+5,10000)
        e=(1-h)**2/(k-1)
        r=delta=F(0)
        if l>=F('.025'):
            for _ in range(16):
                o=(root(r*r+4*vmax/l)-r)/2
                # minimum of 3.6*l*(O^2+rO)-O/2 for O in [0,o]
                w=max(F(0),min(o,1/(F('14.4')*l)-r/2))
                r=max(r,down((delta+F('.5')+F('3.6')*l*w*(w+r)-w/2)/g))
                v=l*r*r*e*(1+e)
                delta=down((r*e/2+F('.8')*v+90*v*v)*k/(k+g))
            if v>vmax: continue
        if h>F('.13'): raise ValueError(('gap',i,float(v),float(r),float(delta)))
        if h>F('.026'):
            d=(root(1+4*vmax/(l*r*r))-1)/2
            assert 2*h*d/(d+(1-h)**2)<=F('.026'), (i,float(2*h*d/(d+(1-h)**2)))
        # Replace r by a uniform bound on r_i/a, a >= a0.
        a0=1+delta/g
        rho=r/a0
        C=F('1.571')-3*rho-23*rho*rho*(1-h)**2
        upper=g/a0-1+4*h+F('.011')*(k-rho)/a0
        upper+= (C*h if C>=0 else C*l*rho/k)
        assert isinstance(upper,F) and isinstance(rho,F)
        assert upper<0,(i,float(upper),float(delta),float(rho))
    print("spectrum and weak curvature passed",k)

if __name__=='__main__':
    spectrum()

S=10**14
P0=F('1.57079632679')
P1=F('1.57079632680')
g=P0-1
coeff=[int(S*F(comb(2*i,i),4**i*(2*i+1))) for i in range(51)]
def roots(p):
    t=isqrt(int(p*S*S))
    return F(t,S),F(t+1,S)
def small(p):
    assert 0<=p<=F('.5')
    c=0
    for a in reversed(coeff):
        c=a+c*p.numerator//p.denominator
    return F(c,S),F(c+6,S)
def values(p):
    x,X=roots(p)
    s,H=roots(1-p)
    if p<=F('.5'):
        a,b=small(p)
        L,U=x*a,X*b
    else:
        a,b=small(1-p)
        L,U=P0-H*b,P1-s*a
    return x,X,s,H,L/X-1,U/x-1,s+x*L-1,H+X*U-1

def scalar():
    def mesh():
        for i in range(1000,9601):
            yield F(i,10000)
        for i in range(1999,199,-1):
            yield 1-F(i,10000)**2
    prev=None
    for q in mesh():
        cur=values(q)
        if prev is not None:
            x,_,_,H,b,_,phi,_=prev
            _,X,s,_,_,B,_,Phi=cur
            A=phi+(1-p)/2
            V=B*B*(F('.25') if p<=F('.5') else p*(1-p))
            assert V<F('.0975')**2,p
            assert A>=F('.5')+F('3.6')*V,p
            assert A/(P1-1)-B>=1-g+23*V,p
            Amax=F('.5')+F('.071')*q
            if p>=F('.5'):
                Amax=min(Amax,Phi+values(1-p)[7])
            assert g-Amax>=F('.8')*V+90*V*V,('deficit',p)
            row=F('4.083')*roots(V)[1]-p*b+V/F('.4725')
            extra=F('.04') if p<=F('.5') else F('.025') if p<=F('.6') else F('.014')
            assert row+extra<F('.25'),('row',p,float(row))
            if p<F('.956')**2:
                rho=max(F('.875'),(A-F('.0102'))/F('.571'))
                lhs=rho*(min(s*(1-s),H*(1-H))-max(0,1-3*p)*B)
                rhs=((F('1.06')+(F('.79')*B+F('.155'))/F('.4725'))*V
                    +max(0,1-5*p/3)*B*(F('1.481')-F('.875')*p))/(1-q)
                assert lhs>rhs,('rotation',p,float(lhs-rhs))
        p,prev=q,cur
    for i in range(1,10000):
        x=F(i,10000)
        y=x+F('.0001')
        T=x*values(x*x)[4]
        if y==1:
            upper=4*roots(1-x)[1]
        else:
            upper=min(F('.026'),1-x)*((1+y)**2/roots(1-y*y)[0]-1)
        assert upper-2*T<F('.011'),('pair',x)
        pure=2*roots(1-x)[1] if y==1 else min(F('.026'),1-x)*(y*y+y)/roots(1-y*y)[0]
        assert pure-T<F('.011'),('pure',x)
    print("scalar checks passed")

if __name__=='__main__':
    scalar()
