# exact check of Theorem 2: M=diag(9/10,1/10), beta=1/3, w1=w2=(sqrt13,sqrt3)/4
import sympy as sp
a,b=sp.symbols('a b',real=True); M=sp.diag(sp.Rational(9,10),sp.Rational(1,10)); be=sp.Rational(1,3)
w=lambda x:sp.Matrix([sp.cos(x),sp.sin(x)]); W=w(a).row_join(w(b)); C=W.T*M*W
L=(1-C[0,0])**2+(1-C[1,1])**2+2*be*C[0,1]**2; f=sp.atan(sp.sqrt(sp.Rational(3,13))); s={a:f,b:f}
ev=lambda e:sp.nsimplify(sp.simplify(e.subs(s)))
H=sp.hessian(L,(a,b)).applyfunc(ev)
print('loss',ev(L),'grad',[ev(sp.diff(L,v)) for v in (a,b)],'Hess',H,'eig',H.eigenvals())
print('C',C.applyfunc(ev),'L_1',ev((1-C[0,0])*C[0,0]-be*C[0,1]**2))
assert H.is_positive_definite
