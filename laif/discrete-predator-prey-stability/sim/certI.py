# inequality (I) for d<=1 (q=1): identity for N and the three inequalities 4*e*C0*{3/4, beta/2, 3(beta-c)/2} > A0^2
import sympy as sp
from bern import certify
R=sp.Rational; e,m,U,W,s,z=sp.symbols('e m U W s z')
C=lambda x:1+m*x+x*x; C0=1-m*e+e*e; be=(4-m+e)/2; A0=1-m+e*(2-m+e); c=R(11,9)+e/3
u=U-s*(U+e); P=lambda x:x**3/3+(m-e)*x**2/2+C0*x          # T0 = P(u)-e*C0*ln x ; u=U-dl, dl=s*W
lhs=P(U)-P(u)+e*C0*(-s)+(-s)*((1+u)*C(U)-C(u))             # (I) without the term -e*C0*h(-s)
N=(A0-be*W+s*W*(1+W/3)).subs(W,U+e)
assert sp.expand(lhs-s**2*(U+e)*N)==0; print('identity ok')
for mm,box in ((1-4*e,(0,R(1,16))),(R(3,4),(R(1,16),R(1,2)))):
    for f in (R(3,4),be/2,R(3,2)*(be-c)):
        Q=sp.factor((4*e*C0*f-A0**2).subs(m,mm)); Q=sp.cancel(Q/e) if box[0]==0 else Q
        r=certify(sp.expand(Q),[e],[box]); print(box,sp.factor(Q),r,[Q.subs(e,b) for b in box]); assert r[0] and all(Q.subs(e,b)>0 for b in box)
