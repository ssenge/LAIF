# Exact check of the numerical inequalities in section 3 of PROOF.md, with the rounded constants r = 0.733, t = 0.6821, th = 0.4162 (ratio 1000/733).
# PROOF.md uses the exact r = (9 + sqrt(209))/32 = 0.733026..., t = 1/(2r), th = (4r-1)r - 1; the inequalities for these values are checked there by hand.
from fractions import Fraction as F
r=F(733,1000); a=1-r; Q=4*r; t=F(6821,10000); th=F(4162,10000); h=F(1,2); H0=3+t; T=2*Q
c={
'Qt<2':Q*t<2,'th':(Q-1)*r-1<th,'4a>1':4*a>1,'2+4a>3>Q':2+4*a>3>Q,
'L1':(Q-2)<4*a,'L2':12*a>Q,'L3':4*a+2>Q,'L4':4+2*a-2*r>Q,
'H1':(2*Q-2)*r<3,'H2':8*(h+a)>T,'H3':6*(h+a)+2*t>T,
'O heavy':3+2*t+F(3,2)>T,'O z all':4+8*a>T,'O z doubled':6-(6-T)*r>T,'O z single':9-4*r>T,
'B1 heavy':3+t+4*a>T*r,'B1 pair':3+t-(T-1)*th-(T-3)*h>0,'B triple':4+7*a>T,
'P1 heavy':2+2*a>Q*r,'P1 pair':Q-1<=2,'P1 omitted':2+a+h-Q*(th+h)>0,
'T V':a+h>r,'T1':(Q+1)/2*H0+1-T*th-Q*(Q-1)>0,'T light':3+t+2+a>T,'T heavy':3+t+2+h>T,
'tiny c':6>=T,'tiny d':2*a>=2*r-1 and h>=2*r-1,'tiny O low/doubled':6-(6-T)*r>T,'tiny O single':F(17,2)-F(7,2)*r>T,
'tiny P':F(9,2)+2*(h+a)>T,'tiny B s':8+t-5*th-h>T,'tiny B q<=2':7-3*r+4*a>T,'tiny B q=4':9-5*r+4*a>T,
'tiny B all, s<=r':F(9,4)+(1+t)/2+2*a+3*(1+2*a)/2>T,'tiny B all, s>r':2+F(3,4)+(1+t)/2+3*r+a>T,
'tiny T s':9+t-5*th-3*(T-H0)/4>T,'tiny T q':8-2*r>T,'8>2Q':8>T,'ratio':1/r<F(13643,10000)}
for k,v in c.items(): print('ok  ' if v else 'FAIL',k)
print('ALL OK' if all(c.values()) else 'SOME FAIL',len(c))
