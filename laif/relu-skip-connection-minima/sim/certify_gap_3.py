"""Compute interval bounds for the one-variable inequalities and numerical constants."""

from math import isqrt
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

# Fixed point endpoints in units of 10^-15. Every division rounds outwards.
M = 10**15


class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        assert self.lo <= self.hi

    def __neg__(x):
        return I(-x.hi, -x.lo)

    def __add__(x, y):
        y = box(y)
        return I(x.lo + y.lo, x.hi + y.hi)

    __radd__ = __add__

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        y = box(y)
        p = [a * b for a in (x.lo, x.hi) for b in (y.lo, y.hi)]
        return I(min(p) // M, -(-max(p) // M))

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = box(y)
        assert y.lo > 0
        return x * I(M * M // y.hi, -(-M * M // y.lo))

    def __rtruediv__(x, y):
        return box(y) / x

    def sqrt(x):
        return I(isqrt(x.lo * M), isqrt(x.hi * M) + 1)

    def above(x, y):
        assert x.lo > box(y).hi, (x.lo, box(y).hi)

    def below(x, y):
        box(y).above(x)


def box(x):
    if isinstance(x, I):
        return x
    assert isinstance(x, (int, F))
    return I((x * M) // 1, -((-x * M) // 1))


def atan_unit(x):
    # atan(x) / x, including its limit at 0
    z = x * x
    v = box(1) / 17
    for j in reversed(range(8)):
        v = box(1) / (2 * j + 1) - z * v
    # Add the first omitted term bound after evaluating the polynomial.
    return v + I(-M, 0) * (z * z * z * z * z * z * z * z * z) / 19


# Machin identity. Explicit alternating-series interval for pi.
def atan_inv(n):
    p = sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(12))
    return I(box(p).lo, box(p + F(1, 25 * n**25)).hi)


pi = 16 * atan_inv(5) - 4 * atan_inv(239)
k = 2 / pi
L = box(F(13, 10))
h = 3 * L / pi
T = box(F(27, 100))
Z = T * T


def verify(t):
    z = t * t
    s = (1 + z).sqrt()
    p = 1 - atan_unit(t)
    A = h * (s - 13 * t / 12) / (1 + k * t * p - k * s)
    B = h + k * A
    c = (13 * h / 12 - A * (t / (1 + s) - k * p)) / s - L / 2
    q = L * L * (1 + z / 4 + 2 * z * z / 35) + t * (
        (A - B) * (A - B) + B * B / 3 + A * t * L - 2 * B * L * (1 + 2 * z / 25)
    )
    e = 8 / pi * (box(1) / 3 - 2 * z / 5 + 3 * z * z / 7)
    d = (
        q
        + (1 - A * z) * e
        - 12 * L / pi * (pi / 8 - box(2) / 9)
        + 2 * t * B * (box(1) / 2 - 3 * z / 8 + 5 * z * z / 16)
    )
    A.above(F(267, 100))
    A.below(F(343, 100))
    B.above(F(294, 100))
    (4 * c - d + 12 * t / 5).above(F(78, 100))
    (9 * c / 10 - 81 * q / 400).above(F(166, 1000))


for i in range(2700):
    verify(I(i * (M // 10000), (i + 1) * (M // 10000)))
print("2700 intervals passed")
# Constants used in the proof
(h * (1 - (1 + 2 * Z) / 12)).above(F(343, 100) * F(3, 10))
(h * Z / 6 / F(3, 10) ** 3).below(k * F(267, 100) * 2 / 3)
(k * F(267, 100)).above(h * (1 + Z).sqrt())
((1 + 6 * Z / 5) * (1 + 6 * Z / 5) * (1 - 2 * Z)).above(1)
((1 + 4 * Z) * (1 + 4 * Z) * (1 - Z) * (1 - Z) * (1 - Z) * (1 - Z) * (1 - Z)).above(
    (1 + 3 * Z / 5) * (1 + 3 * Z / 5)
)
B = box(F(294, 100))
((box(4) / 3 - pi / 2) * B + L / 2).below(0)
f = 1 + 2 * Z / 3
(pi * h * h * f * f / 6 + (box(4) / 3 - pi / 2) * B * B + L * B - pi * h * h / 2).below(
    F(24, 100)
)
(3 / (2 * pi * (1 - Z) * (1 - Z))).below(F(56, 100))
(F(166, 1000) * T * T * T / 2).above(F(16, 10000))
(
    (box(166) / 1000 - F(81, 400) * F(24, 100) * 2 * F(195, 1000))
    * 3
    * F(195, 1000) ** 3
    / 2
).above(F(16, 10000))
# Elementary comparisons for the norms, the sign regions and the final bound
(F(15, 8) * (1 + Z).sqrt()).below(2)
(box(F(48, 100)) * 2 + F(48, 100) ** 2 * Z).below(1)
(F(343, 100) * Z).below(1)
(8 * Z).below(1)
(3 * box(F(166, 1000)) - 4 * 2 * F(81, 400) * F(24, 100) * T).above(0)
assert all((n + 2) ** 3 * (n + 1) < (n + 3) ** 3 * n for n in (1, 2))
print("constant checks passed")
