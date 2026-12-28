"""Condition (8) for the data of Lemma 6, from the raw vectors, all ordered pairs, plus the choice of N and constants in section 13.
N = 6: exact rationals in Q(sqrt 3) avoided by using inner products in Q(cos) (cos(n pi/3) is rational). Other N: rigorous interval arithmetic, 200 bits."""
from fractions import Fraction as Fr
from mpmath import iv, mpf
iv.prec = 200

def cosN(N, exact):
    if exact:
        t = {0: Fr(1), 1: Fr(1, 2), 2: Fr(-1, 2), 3: Fr(-1), 4: Fr(-1, 2), 5: Fr(1, 2)}
        assert N == 6
        return lambda n: t[n % 6]
    tab = [iv.cos(2 * iv.pi * n / N) for n in range(N)]
    tab[0] = iv.mpf(1)
    return lambda n: tab[n % N]

# every vector is (coefficient, exponent): coefficient * w^exponent; <c w^r, d w^s> = c d cos((r-s) theta)
def check(N, lam, f1, f2, exact=False, shrink=1):
    c = cosN(N, exact)
    sig = 1 - c(1)
    lim = sig * sig / (64 * lam)
    m1, m2 = f1 * lim, f2 * lim
    P = shrink * sig / (8 * lam)
    def ip(u, v): return sum((a * b * c(r - s) for a, r in u for b, s in v), 0 * lam)
    def sub(u, v): return u + [(-a, r) for a, r in v]
    A = [(0, [(1, k)], [(1, k)], [(-m1, k)], [(-P, k)]) for k in range(N)]
    B = [(1, [(1, k + 1)], [(1, k)], [(P, k + 1)], [(m2, k)]) for k in range(N)]
    pts = A + B
    lo, hi = [], []            # delta > each lo, delta < each hi
    ok = True
    for j, (dj, xj, yj, pj, qj) in enumerate(pts):
        for i, (di, xi, yi, pi_, qi) in enumerate(pts):
            if i == j: continue
            dp, dq = sub(pj, pi_), sub(qj, qi)
            g = -ip(pi_, sub(xj, xi)) - ip(qj, sub(yj, yi)) - lam / 2 * (ip(dp, dp) + ip(dq, dq))
            if dj == di: ok &= bool(g > 0)
            elif dj: lo.append(-g)
            else: hi.append(g)
    ok &= all(bool(h > l) for h in hi for l in lo)
    return ok

if __name__ == "__main__":
    fr = [Fr(1), Fr(1, 2), Fr(1, 10**6)]
    for lam in (Fr(1), Fr(3, 7), Fr(50)):
        for a in fr:
            for b in fr: assert check(6, lam, a, b, exact=True)
    print("N=6 exact rational: (8) holds for all 132 ordered pairs, 27 parameter choices")
    for N in list(range(7, 26)) + [40]:
        for a, b in ((1, 1), (1, 1e-6), (1e-6, 1)):
            assert check(N, iv.mpf(1), iv.mpf(a), iv.mpf(b)), (N, a, b)
    print("N=7..25, 40 interval arithmetic: (8) holds")
    # the test has power: it must fail when m is far above the bound or P is far too small
    assert not check(6, Fr(1), Fr(40), Fr(40), exact=True) and not check(6, Fr(1), Fr(1), Fr(1), exact=True, shrink=Fr(1, 10))
    # section 13: smallest N with 2 sin(pi/N) <= t/2, on a fine grid of t including t = 2
    import math
    worst = 9
    for n in range(1, 200001):
        t = 2 * n / 200000
        N = 6 if t == 2 else max(6, math.ceil(math.pi / math.asin(t / 4) - 1e-12))
        be = 2 * math.sin(math.pi / N)
        assert be <= t / 2 + 1e-12 and (N == 6 or 2 * math.sin(math.pi / (N - 1)) > t / 2 - 1e-12)
        worst = min(worst, be**4 / 256 / (t / 10) ** 4)
    print("section 13: min over t of (sigma^2/64)/(t/10)^4 =", worst); assert worst > 1
