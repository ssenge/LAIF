"""Exact certificate for PROOF_MATCHED.md. All real constants are Fraction strings."""
from fractions import Fraction as F
from math import isqrt, comb
if not __debug__: raise RuntimeError('Assertions required')
def rat(*xs):
    assert all(type(x) is F for x in xs),xs
def integer(*xs):
    assert all(type(x) is int for x in xs)
def R(x):
    assert type(x) in (str,int,F)
    v=F(x)
    rat(v)
    return v
S=10**14
P0,P1=R('1.57079632679'),R('1.57079632680')
g=P0-1
coeff=[int(S*F(comb(2*i,i),4**i*(2*i+1))) for i in range(51)]
integer(S,*coeff)
zero,one=R(0),R(1)
vmax=R('.0975')**2
rat(g,vmax)
def roots(p):
    rat(p)
    t=isqrt(int(p*S*S))
    integer(t)
    return R(t)/S,R(t+1)/S
def small(p):
    rat(p)
    assert 0<=p<=R('.5')
    c=0
    for a in reversed(coeff):
        c=a+c*p.numerator//p.denominator
        integer(c)
    return R(c)/S,R(c+6)/S
def values(p):
    rat(p)
    if not p:return zero,zero,one,one,zero,zero,zero,zero
    x,X=roots(p)
    s,H=roots(1-p)
    if p<=R('.5'):
        a,b=small(p)
        L,U=x*a,X*b
    else:
        a,b=small(1-p)
        L,U=P0-H*b,P1-s*a
    out=x,X,s,H,L/X-1,U/x-1,s+x*L-1,H+X*U-1
    rat(a,b,L,U,*out)
    return out
def machin():
    def atan(q):
        integer(q)
        y=sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(20))
        rat(y)
        return y,y+F(1,41*q**41)
    l,h=atan(5)
    L,H=atan(239)
    rat(l,h,L,H)
    assert P0<8*l-2*H<8*h-2*L<P1
def fixed():
    for x,b in [('.337','.021'),('.6','.0726'),('.519','.052'),('.86','.205')]:
        assert values(R(x)**2)[5]<R(b)
    for x,b in [('.24','.18'),('.519','.2')]:
        assert values(R(x)**2)[5]<R(b)*R(x)**2
    assert values(R('.855')**2)[4]>R('.199')
    assert R('.975')*(1+values(R('.975')**2)[4])>1
    assert values(R('.1'))[5]<R('.0177')
    assert R('.754')*R('.21')>R('.0975')+R('1.021')*(R('.096')-R('.85')*R('.21')**2)
    assert 1+R('1.021')*roots(R('.096')/R('.09'))[1]<R('2.06')
    assert R('.571')-R('.06')+R('.14')*R('.096')+R('.034')<R('.56')
    assert R('.5')+R('.071')*R('.36')<g*(R('.926')-R('.14')*R('.015'))
    assert R('.855')*R('.199')-R('.2')*R('.519')**3>R('.142')
    assert R('.85')*R('.855')*(R('.199')-R('.052'))>R('.519')*(R('.2')*R('.46')+R('.085')*R('1.15'))
    assert vmax+R('.096')**2<=R('.137')**2
    for c,b in [(R('.21'),R('.025')),(R('.24'),R('.034'))]:
        e=R('.18')*c
        rat(c,b,e)
        assert e*(R('.274')+e*R('.096'))+e*R('.096')+R('1.246')*e*c<b
def spectrum():
    for i in range(5000,10000):
        integer(i)
        x,y=F(i,10000),F(i+1,10000)
        T=x*values(x*x)[4]
        cap=min(R('.026'),1-x)
        a,b=(4*roots(cap)[1],2*roots(cap)[1]) if y==1 else (
            cap*((1+y)**2/roots(1-y*y)[0]-1),cap*(y*y+y)/roots(1-y*y)[0])
        rat(x,y,T,cap,a,b)
        assert a<2*T and b<T,(i,a-2*T,b-T)
    for i in range(260,1071):
        integer(i)
        l,h=F(i,10000),F(i+1,10000)
        r=zero
        for j in range(12):
            integer(j)
            o=(roots(r*r+4*vmax/l)[1]-r)/2
            w=max(zero,min(o,1/(R('14.4')*l)-r/2))
            r=max(r,F(int(10**6*(R('.5')+R('3.6')*l*w*(w+r)-w/2)/R('.571')),10**6))
            rat(l,h,o,w,r)
        assert r>=R('.60')
        if i<500:
            s=roots(1-o/r)[0]
            bound=h*(1+(3+4*roots(o)[1]+o)/s)
            rat(s,bound)
            assert bound<R('.429'),(i,bound)
        else:
            assert r>R('.75') and o/r<R('.52')**2
        if i==1070: assert r>R('.85') and o<R('.096')
    print('spectrum ok')
def scalar():
    for i in range(1000,9996):
        integer(i)
        p,q=F(i,10000),F(i+1,10000)
        x,_,s,H,b,_,phi,_=values(p)
        _,X,t,_,_,B,_,Phi=values(q)
        A=phi+(1-p)/2
        V=B*B*(R('.25') if p<=R('.5') else p*(1-p))
        U=min(R('.5')+R('.071')*q,Phi+values(1-p)[7])
        rat(p,q,A,V,U)
        assert V<vmax and A>=R('.5')+R('3.6')*V,i
        assert A/(P1-1)-B>=1-g+23*V,i
        assert (U-g)/g+R(".000001")+(1-p)*B+R('.14')*R('.096')+R('.0042')<R('.04'),('col',i)
        if p>=R('.855')**2:continue
        assert U<g-R('.06')*(P1-1),('A',i)
        o=min(V/R('.09'),(roots(R('.85')**2+4*V/R('.107'))[1]-R('.85'))/2)
        c=min(R('.24'),R('2.06')*roots(V)[1]/(R('.85')-o))
        if q>=R('.6')**2 and p<R('.6'):
            assert X*c+H*roots(1-c*c)[1]<R('.86'),('y',i)
        m=B if q<=R('.36') else R('.205')
        left=R('.85')*(t**3*(1-H)-max(zero,1-3*p)*B*(1-p))
        right=V+R('.56')*o+max(zero,1-5*p/3)*m*(R('1.04')-R('.85')*p)
        rat(o,c,m,left,right)
        assert left>right,('rotation',i,left-right)
    print('scalar ok')
def dual():
    # ascending x. The last interval ends at x=1.
    grid=[F(i,10000)**2 for i in range(8550,9901,2)]
    grid.extend([1-F(i,1000)**2 for i in range(141,-1,-1)])
    rat(*grid)
    rows=[]
    for p,q in zip(grid,grid[1:]):
        assert p<q
        x,_,_,H,b,_,phi,_=values(p)
        _,X,s,_,_,B,_,Phi=values(q)
        X=min(X,one)
        bt=values(1-p)[5]
        A=phi+(1-p)/2
        D=q*B+(1-p)*bt
        v=q*B*B*(1+X)/2
        z=R('.21')
        w=max(zero,min(R('1.085'),max(R('.58')-6*(x-R('.93')),R('1.16')-12*(x-R('.855'))),R('.37')-22*(x-R('.97'))))
        lo=A/R('.571')
        u=(Phi+values(1-p)[7])/g
        hi=u+R('.14')*R('.096')
        om=(roots(1+4*v*2*(1-X)/R('.107'))[0]-1)/2
        rat(z,w,lo,u,hi,om)
        assert b>bt
        budgets=[]
        for t in (zero,bt):
            slope=w*(s*(1-H)+(3*p-1)*t)*(1+x)/2-1/R('3.16')
            assert slope<0,(p,w,slope)
            for a in (one,R('1.15')):
                base=x*(1+x)/2*(b-t)-w*v+slope*(a-1+u)
                inv=R('.107')*(a-R('.15')+om)/v
                bud=z-R('1.025')*(1-x)+base*inv-R('.86')*2*(1-X)*slope
                rat(t,slope,a,base,inv,bud)
                assert base>0,(p,t,w,base)
                budgets.append(bud)
        budget=min(budgets)
        rat(budget)
        def down(y):
            rat(y)
            return y.numerator*10**7//y.denominator
        assert down(w)*one==w*10**7
        rows.append((down(w),-down(-D),down(budget),down(lo),-down(-hi)))
    worst=10**14
    for w,D,bud,l,u in rows:
        integer(w,D,bud,l,u)
        for v,E,bd,ll,uu in rows:
            if v>w:continue
            gap=(bud+bd)*10**7-w*(E+250000)-v*(D+250000)-(w-v)*(u-ll)
            integer(gap)
            if gap<worst:
                worst=gap
                params=(w,v,D,E,bud,bd)
    assert worst>0,(worst,params)
    print('pair certificate ok',len(rows),worst)
if __name__=='__main__':
    machin()
    fixed()
    spectrum()
    scalar()
    dual()
