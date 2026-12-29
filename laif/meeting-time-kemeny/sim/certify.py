"""Proves the finite statement of GENERAL.md, Section 7, in ball arithmetic (python-flint).
Usage: python certify.py [N], default 200: the gain to be proved is 1/N, so that m(x,y) <= (3/2 - 1/N) K.

The square 0 <= s, theta <= 1 is cut into boxes, and on each box one of (B), (J), (L) is proved at the worst corner.
In (L) the range of xi is cut into intervals in the same way. All ends of boxes are floats and are converted exactly.
A comparison of balls is true only if it holds for all their points, so rounding cannot make a false case pass."""
import sys
from flint import arb, ctx

ctx.prec = 80
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
GAIN = 1 / arb(N)
count = dict(B=0, J=0, L=0, intervals=0)


def low(a): return arb(a).lower()
def upp(a): return arb(a).upper()


def B(s1, s2, th, L, S, num):
    """Upper bound of B(s,theta;L,S) for s1 <= s <= s2, theta <= th; num is arb (proof) or float (choice of L, S)."""
    s1, s2, th, L, S = map(num, (s1, s2, th, L, S))
    half = num(0.5)
    M = (1 - s1 * s1) / 2
    eta = (s2 / 2 + (s2 * s2 / 4 + (M + 2 * s2) / (4 * (L - 1)))**half)**2
    if not eta < S:
        return num(9)
    om = th * (L - half) / S
    return M + (S / 2 + s2 * (th * (om + om * om / 4))**half + th * om / 2) / (1 - eta / S)**2


PAIRS = [(1 + 1.25**i, 1.15**-j) for i in range(-4, 22) for j in range(-4, 20)]


def case_B(s1, s2, th2):
    L, S = min(PAIRS, key=lambda q: B(s1, s2, th2, *q, float))
    return B(s1, s2, th2, L, S, arb) <= arb(3) / 2 - GAIN


def ell(xi):
    """The nondecreasing function l(xi) of Lemma 8(c), rounded down."""
    if xi < 1:
        return low(xi * xi / (1 + xi))
    kappa, j = arb(3) / 2, 2
    while xi * xi >= j:
        kappa, j = kappa * (2 * j + 1) / (2 * j), j + 1
    return low(kappa - 1)


def case_L(s1, s2, th1, th2):
    g = low((s1 * s1 - th2) / 2).max(low(7 * th1 / 100))

    def interval(x1, x2, depth):
        count['intervals'] += 1
        a, b = arb(x1), arb(x2)
        q = low((b * b).exp() * b.erfc())                      # at most e^(xi^2) erfc(xi) on the interval
        beta1 = low(th1 + th1 * ell(a) / (1 - q))              # beta1 <= beta <= beta2
        beta2 = upp(th1 + (upp(th2 * (4 * (1 + b * b) / arb.pi()).sqrt()) - th1) / (1 - q)).min(arb(1))
        psi = arb(0)
        if beta2 <= s1 * s1:
            psi = (s1 * s1 - beta2) / 2
        elif beta1 >= s2 * s2:
            psi = (beta1.sqrt() - s2)**2 / 2
        if q * g + (1 - q) * psi >= GAIN:
            return True
        mid = (x1 + x2) / 2
        return depth > 0 and interval(x1, mid, depth - 1) and interval(mid, x2, depth - 1)

    end = float(((1 - th1) / th1).sqrt().mid()) * (1 + 1e-9) + 1e-9
    if not arb(end)**2 * th1 >= 1 - th1: return False
    return interval(0.0, end, 12)


def cover(s1, s2, th1, th2, depth=0):
    a1, a2, b1, b2 = map(arb, (s1, s2, th1, th2))
    if case_B(s1, s2, th2):
        count['B'] += 1
        return True
    if (a1 * a1 - (4 * b2 / arb.pi()).sqrt()) / 2 >= GAIN:
        count['J'] += 1
        return True
    if th1 > 0 and case_L(a1, a2, b1, b2):
        count['L'] += 1
        return True
    if depth == 22:
        print("not proved on the box", s1, s2, th1, th2)
        return False
    if depth % 2:
        mid = (s1 + s2) / 2
        return cover(s1, mid, th1, th2, depth + 1) and cover(mid, s2, th1, th2, depth + 1)
    mid = (th1 + th2) / 2
    return cover(s1, s2, th1, mid, depth + 1) and cover(s1, s2, mid, th2, depth + 1)


if not cover(0.0, 1.0, 0.0, 1.0):
    sys.exit(f"not proved for the gain 1/{N}")
print(f"Proved for all s in [0,1] and theta in (0,1]: one of (B), (J), (L) holds with the gain 1/{N}.")
print(f"With GENERAL.md: m(x,y) <= (3/2 - 1/{N}) K for every finite irreducible reversible chain.")
print(f"Boxes settled by (B): {count['B']}, (J): {count['J']}, (L): {count['L']}; intervals of xi: {count['intervals']}.")
