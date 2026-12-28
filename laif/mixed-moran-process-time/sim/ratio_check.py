"""Period drift for spine degrees (a,b,c). kap = 1-2 lam = P(dB)-P(Bd).
R(a,b) = pi(next)/pi(this) = (lam a+(1-lam) b)/(lam b+(1-lam) a) = (1+kap t)/(1-kap t), t=(b-a)/(b+a).
Claim checked symbolically: N-M factors as kap (1-kap^2) (a-b)(b-c)(c-a) times a non-zero constant, where N/M = R(a,b)R(b,c)R(c,a),
so the drift vanishes iff lam in {0,1/2,1} or two of a,b,c are equal.  Any distinct triple works for EVERY other lam."""
import sympy as sp
from fractions import Fraction as F
from itertools import permutations
a, b, c, l = sp.symbols('a b c lambda', positive=True)
num = lambda x, y: l*x + (1-l)*y
N = num(a, b)*num(b, c)*num(c, a); M = num(b, a)*num(c, b)*num(a, c)
print(sp.factor(N - M))
k = 1 - 2*l
q = sp.simplify((N - M)/(k*(1-k**2)*(a-b)*(b-c)*(c-a)))
print('quotient', q); assert q.is_number and q != 0
def R(x, y, lam): return (lam*x+(1-lam)*y)/(lam*y+(1-lam)*x)
for lam in [F(1, 10**6), F(1, 100), F(1, 3), F(49, 100), F(1, 2)-F(1, 10**6), F(51, 100), F(9, 10), 1-F(1, 10**6)]:
    p = R(2, 3, lam)*R(3, 4, lam)*R(4, 2, lam); r = R(4, 3, lam)*R(3, 2, lam)*R(2, 4, lam)
    assert p != 1 and p*r == 1
    print('lam=%s  period ratio (2,3,4) = %.12f' % (lam, float(p)))
for lam in (F(0), F(1, 2), F(1)):
    assert all(R(x, y, lam)*R(y, z, lam)*R(z, x, lam) == 1 for x, y, z in permutations((2, 3, 4)))
print('OK')
