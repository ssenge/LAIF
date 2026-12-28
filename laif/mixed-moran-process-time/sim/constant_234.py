# certify (3.4): for lam in (0,1/2): ln g >= 2 lam mu (1-2lam)/27, via g-1 = 2 lam mu (1-2lam)/Y and ln(1+x) >= x/(1+x)
import sympy as sp
l=sp.symbols('l'); m=1-l
f=lambda a,b:(l*a+m*b)/(l*b+m*a)
g=f(2,3)*f(3,4)*f(4,2); Y=(2+l)*(3+l)*(4-2*l); q=2*l*m*(1-2*l)
assert sp.simplify(g-1-q/Y)==0
# x/(1+x) with x=q/Y equals q/(Y+q); claim q/(Y+q) >= q/27, i.e. Y+q <= 27 on [0,1/2]
h=sp.Poly(sp.expand(27-Y-q),l)
print(h, "roots in [0,1/2]:", h.count_roots(0,sp.Rational(1,2)), "value at 0:", h.eval(0))
assert h.count_roots(0,sp.Rational(1,2))==0 and h.eval(0)>0
print("ok")
