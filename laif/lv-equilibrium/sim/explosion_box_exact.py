"""Exact rational proof of case (c) of Proposition 6 of explosion.md: gamma in (0,1], alpha in [1/2,1], y in [1/10, 1-c0].
Uses only a step bound of Q'' (giving Ilow), log 2-H(1/2+x) >= 2x^2+4x^4/3+32x^6/15 (truncated positive series), rho >= 1-c^2/2.
Also proves Q''(0.405) < 0.462, the numeric input of the bound on I. No floating point decides anything."""
from fractions import Fraction as Fr
from math import isqrt
N=10**12
sqlo=lambda x: Fr(isqrt(x.numerator*N*N//x.denominator),N)
squp=lambda x: sqlo(x)+Fr(1,N)
PIlo,PIup=Fr(314159265,10**8),Fr(314159266,10**8)
c0lo,c0up=sqlo(2/PIup),squp(2/PIlo)
assert c0lo>Fr(7978,10000) and c0up<Fr(7980,10000)
# --- Q''(a)=1-h(h+a), h=phi/Phi, increasing in a >= 0: upper bounds at rational points (alternating series)
w_lo,w_up=sqlo(1/(2*PIup)),squp(1/(2*PIlo))
def Q2(a):
    e=a*a/2; h=w_lo*(1-e+e**2/2-e**3/6)/(Fr(1,2)+w_up*(a-a**3/6+a**5/40)); return 1-h*(h+a)
a=Fr(405,1000); assert Q2(a)<Fr(462,1000); print("Q''(0.405) <",float(Q2(a)))
q=[Q2(Fr(i+1,20)) for i in range(11)]
def Ilow(y):  # I(c0+y) >= a y-int_0^a (a-s)Q''(s)ds at a=2.5y, Q'' <= q[i] on [i/20,(i+1)/20]
    a=Fr(5,2)*y; assert a<=Fr(11,20)
    p=lambda s: max(a-s,Fr(0))**2/2
    return a*y-sum(q[i]*(p(Fr(i,20))-p(Fr(i+1,20))) for i in range(11))
assert 1-2/PIup<Fr(364,1000) and 2*(1-c0lo)<a
# --- boxes
T=lambda x: 2*x**2+Fr(4,3)*x**4+Fr(32,15)*x**6
def low(a0,a1,y0,y1):
    c1=min(c0up+y1,Fr(1)); rho=1-c1*c1/2
    A4=min(2*x*rho+4*(1-x)/PIup for x in (a0,a1))
    d=max(squp(a1/2)*c1-c0lo*(1-a1),Fr(0))
    return T(a0-Fr(1,2))+a0*Ilow(y0)-d*d/A4
ymax=1-c0lo; st=[(Fr(1,2),Fr(1),Fr(1,10),ymax)]; n=0; worst=1; area=Fr(0)
while st:
    b=st.pop(); v=low(*b)
    if v>0: n+=1; worst=min(worst,v); area+=(b[1]-b[0])*(b[3]-b[2]); continue
    a0,a1,y0,y1=b; assert a1-a0>Fr(1,10**5),(float(a0),float(y0),float(v))
    if a1-a0>=(y1-y0): m=(a0+a1)/2; st+=[(a0,m,y0,y1),(m,a1,y0,y1)]
    else: m=(y0+y1)/2; st+=[(a0,a1,y0,m),(a0,a1,m,y1)]
assert area==Fr(1,2)*(ymax-Fr(1,10))           # the accepted boxes tile the whole rectangle
print('case (c) proved, boxes',n,'smallest accepted bound',float(worst))
m=min((float(low(x,x,y,y)),float(x),float(y)) for x in [Fr(1,2)+Fr(i,400) for i in range(201)] for y in [Fr(1,10)+(ymax-Fr(1,10))*Fr(j,40) for j in range(41)])
print('margin of the inequality itself on a point grid (value, alpha, y):',m)
