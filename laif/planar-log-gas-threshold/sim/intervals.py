"""Certificate for Theorem 4(b), n = 3, 3.54 <= a <= 14: exact rational values at even a, logarithms enclosed by interval
arithmetic (mpmath.iv). Each lower bound of the margin is concave in a on a piece, so its two end points are enough."""
from fractions import Fraction as Fr
from mpmath import iv, mp
from exact import n3
iv.dps = 40
R = lambda q: iv.mpf(q.numerator)/q.denominator
L = lambda q: iv.log(R(q))
T = {2*k: n3(k) for k in range(9)}
y = {a: L(v[2]) for a, v in T.items()}; e = {a: L(v[3]) for a, v in T.items()}
def margin(a, l, side):  # lower end of the enclosure of log((3a+12) y/e), l <= a <= l+2
    t = R((Fr(a)-l)/2)
    lo = y[l]+t*(y[l]-y[l-2]) if side == 0 else y[l+2]+(1-t)*(y[l+2]-y[l+4])
    return mp.mpf((L(Fr(3*a+12))+lo-(1-t)*e[l]-t*e[l+2]).a)
for l in range(2, 14, 2):
    x0 = max(Fr(354, 100), Fr(l)); best = None
    for i in range(41):  # split point m: left bound on [x0,m], right bound on [m,l+2]
        m = x0+(l+2-x0)*Fr(i, 40)
        v = min(margin(m, l, 1), margin(Fr(l+2), l, 1), *([margin(x0, l, 0), margin(m, l, 0)] if i else []))
        if best is None or v > best[0]: best = (v, m)
    print('piece', float(x0), l+2, 'split', float(best[1]), 'margin >=', mp.nstr(best[0], 6)); assert best[0] > 0
