# Lemma 7 and the constants of Section 5 in ball arithmetic
from flint import arb,arb_series,ctx
ctx.prec=200
def coef(p):                                             # p an arb_series; H(Y)=-Y^3+A Y^2-B Y+C
    e=lambda c:(p*arb(c).log()).exp()
    return e(6),e(15)-3,e(20)-2*e(6)
def disc(P):                                             # value and derivative of the discriminant of Y^3-A Y^2+B Y-C
    A,B,C=coef(arb_series([P,1],2)); D=A*A*B*B-4*B*B*B-4*A*A*A*C-27*C*C+18*A*B*C
    return D[0],D[1]
def dm(P): c=arb(P.mid()); return disc(c)[0]+disc(P)[1]*(P-c)       # mean value form
def H2(P): A,B,C=coef(arb_series([P,1],1)); return (-8+4*A-2*B+C)[0]
def cover(a,b,test):                                     # adaptive cover of [a,b]
    st=[(a,b)]; n=0
    while st:
        x,y=st.pop(); n+=1; assert y-x>1e-13,(x,y)
        if not test(arb((x+y)/2,(y-x)/2*1.0001)): m=(x+y)/2; st+=[(x,m),(m,y)]
    return n

assert disc(arb('1.2012617'))[0]<0<disc(arb('1.2012618'))[0]
print('cover sizes',cover(1+1/128,1.2005,lambda P:dm(P)<0),cover(1.2005,1.202,lambda P:disc(P)[1]>0),
      cover(1.202,2.42,lambda P:dm(P)>0),cover(1.2,2.42,lambda P:H2(P)>0))
A,B,C=[x[0] for x in coef(arb_series([arb('1.202'),1],1))]
h=lambda y:-y**3+A*y*y-B*y+C
assert h(arb(2))>0 and h(arb('2.09'))<0<h(arb(3)) and h(arb(6))<0      # p=1.202: three zeros > 2
assert (arb(5)/12)**arb('0.2012')<arb(24)/25             # k=4
assert (arb(9)/16)**arb('2.41')<arb(1)/4                 # Lemma 2, n=6
q=arb('0.2012'); r2,r3=(arb(8)/15)**q,(arb(9)/16)**q     # ranges of v, e, g
assert 1-r2*r3>arb('0.2') and 1/(1-r3)<arb('9.2') and 1/(1-r2)<arb('8.5')
print('constants ok')
def d2(P):                                               # D''/2
    A,B,C=coef(arb_series([P,1],3)); return (A*A*B*B-4*B*B*B-4*A*A*A*C-27*C*C+18*A*B*C)[2]
print("D''<0 on [1,1+1/128], cover size",cover(1.0,1+1/128,lambda P:d2(P)<0))      # D(1)=D'(1)=0, as H_1=-(Y-2)^3
