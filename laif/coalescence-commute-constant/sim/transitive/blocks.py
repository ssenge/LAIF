"""Positivity steps in the proofs of Theorem V, parts 1 and 2 (exact, sympy). Notation as in TRANSITIVE.md, Section 3.

A rational function is accepted if its numerator and denominator have only coefficients >= 0 and do not vanish
when the integer variables are 0. It is then positive for g > 0, or for g = -1/(1+h) with h >= 0.
"""
from sympy import Poly, cancel, expand, fraction, symbols, together


def positive(e, integers, rate, strict_at_zero):
    for q in fraction(cancel(together(e))):
        p = Poly(expand(q), *integers, rate)
        assert all(c >= 0 for c in p.coeffs())
        rest = Poly(p.as_expr().subs({x: 0 for x in integers}), rate)
        assert not rest.is_zero
        if strict_at_zero:
            assert rest.eval(0) > 0


a, t, w, s, q, e, g, h = symbols("a t w s q e g h", nonnegative=True)

for sg in (1, -1):
    G, rate = (g, g) if sg > 0 else (-1 / (1 + h), h)

    # two blocks of m states, v = (a, c), a < c < m
    c = a + 1 + t
    m = c + 1 + w
    n, j = 2 * m, a + c + 1
    Ds = lambda x: n + G * x
    d = lambda x: x * Ds(x - 1)
    p = lambda x: (m - x) / Ds(x)
    phi = lambda x: (m - x) * (j + G * x) / Ds(x)
    lam = (m - 1) * (1 + G) + n - m
    D = lambda x, y: j * lam - (1 + G) * (x * (m - x) + y * (m - y))
    X = d(a+1)*p(c) + d(c)*p(a+1) - d(a)*p(c+1) - d(c+1)*p(a) - D(a+1, c) + D(a, c+1)
    Phi = sg * (phi(a+1) + phi(c) - phi(a) - phi(c+1))
    if sg > 0:
        Lam, f = D(a, c+1) - d(a)*p(c+1) - d(c+1)*p(a), phi(a) + phi(c+1)
    else:
        Lam, f = D(a+1, c) - d(a+1)*p(c) - d(c)*p(a+1), phi(a+1) + phi(c)
    E = Phi / f
    zp, zm = Ds(a) / Ds(c-1), Ds(c) / Ds(a-1)          # z(a+1,c-1)/z(a,c) and z(a-1,c+1)/z(a,c)
    cp, cm = d(c) * p(a+1), d(a) * p(c+1)
    if sg > 0:
        gap = D(a+1, c) + (1+E)*d(c+1)*p(a) - cp - cp*zp - (1+E)*cm*zm
    else:
        gap = D(a, c+1) + (1+E)*d(a+1)*p(c) - cm - (1+E)*cp*zp - cm*zm
    positive(Phi / (c-a), (a, t, w), rate, sg < 0)
    positive(Lam, (a, t, w), rate, True)
    positive(f, (a, t, w), rate, True)
    positive((sg*X + E*Lam) / (c-a), (a, t, w), rate, sg < 0)   # (i)
    positive(gap, (a, t, w), rate, True)                        # (ii)

    # blocks of 2 states; apart from the blocks i and l: s full, q with one state, e empty
    n = 2 * (s + q + e + 2)
    j = 2*s + q + 2
    d1, d2, p0, p1 = n, 2*(n + G), 2/n, 1/(n + G)
    lam = 1 + G + n - 2
    Dk, Dk1 = j*lam - (1 + G)*(q + 2), j*lam - (1 + G)*q
    B = 2*p1 - p0
    X = 2*d1*p1 - d2*p0 - Dk + Dk1 + B*(s*d2 + q*d1) - 2*G*(e*p0 + q*p1)
    positive(sg * X, (s, q, e), rate, sg < 0)
    others = 4*s*e + q*(q-1) + 2*s*q + 2*q*e
    positive(Dk - others, (s, q, e), rate, True)
    positive(Dk1 - others, (s, q, e), rate, True)
print("all positivity conditions for block networks hold")
