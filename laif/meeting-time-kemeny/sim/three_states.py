"""Theorem 2: exact expansion of the numerator P of K - m(0,1) for three states (sympy)."""
import sympy as sp

u0, u1, u2, a, b, c = v = sp.symbols("u0 u1 u2 a b c")
s = u0 + u1 + u2
e1 = s * (a * b + a * c + b * c)
e2 = u0 * u1 * (b + c) + u0 * u2 * (a + c) + u1 * u2 * (a + b)
A = sp.Matrix([[u1 * (a + b) + u0 * (a + c), -u0 * c, -u1 * b],
               [-u0 * c, u2 * (a + b) + u0 * (b + c), -u2 * a],
               [-u1 * b, -u2 * a, u2 * (a + c) + u1 * (b + c)]])
D = sp.Poly(sp.expand(A.det()), *v)
assert min(D.coeffs()) > 0
A1 = A.copy()
A1[:, 0] = sp.Matrix([u0 * u1, u0 * u2, u1 * u2])           # s * m(0,1) = det(A1) / D
# K - m(0,1) = (e2 * D - e1 * det(A1)) / (s * e1 * D)
P, rest = sp.div(sp.Poly(sp.expand(e2 * D.as_expr() - e1 * A1.det()), *v), sp.Poly(u2, *v))
assert rest.is_zero
squares = (a * b**2 * c * (u0 * u1 * (u0 - u1)**2 + u1 * u2 * (2 * u0**2 - u0 * u1 + u1**2))
           + a * b * c**2 * (u0 * u1 * (u0 - u1)**2 + u0 * u2 * (2 * u1**2 - u0 * u1 + u0**2)))
remaining = sp.Poly(P.as_expr() - sp.expand(squares), *v)
assert len(P.terms()) == 57 and len(remaining.terms()) == 45 and min(remaining.coeffs()) > 0
print("P has 57 terms; without the two brackets 45 terms with positive coefficients remain")
