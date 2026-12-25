"""Certify the bounds for three weights using integer intervals of mesh 10**-15."""

from math import isqrt, comb, lcm
from functools import cache

S = 10**15


class I:
    """Closed interval [lo/S, hi/S]."""

    __slots__ = ("lo", "hi")

    def __init__(self, l, h):
        assert l <= h
        self.lo, self.hi = l, h

    def __add__(a, b):
        b = iv(b)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-iv(b))

    def __rsub__(a, b):
        return iv(b) + (-a)

    def __mul__(a, b):
        b = iv(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = iv(b)
        assert b.lo > 0
        return a * I(S * S // b.hi, -(-S * S // b.lo))

    def pos(a):
        return I(max(a.lo, 0), max(a.hi, 0))

    def root(a):
        assert a.lo >= 0
        return I(isqrt(a.lo * S), isqrt(a.hi * S) + 1)


def iv(n):
    if isinstance(n, I):
        return n
    assert isinstance(n, int)
    return I(n * S, n * S)


def rat(a, b):
    assert b > 0
    return I(a * S // b, -(-a * S // b))


def box(i, n):
    return I(i * S // n, -(-(i + 1) * S // n))


def minimum(a, b):
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def m(a):
    return rat(a, 1000)


alpha = I(1570796326794896, 1570796326794897)
coeff = [rat(comb(2 * n, n), 4**n * (2 * n + 1)) for n in range(50)]


@cache
def endpoint(r):
    assert 0 <= r <= S
    x = I(r, r)
    if 2 * r <= S:
        # The tail in scaled Horner form before 50 steps is bounded by 2.
        U = I(0, 2 * S)
        for c in reversed(coeff):
            U = c + x * U
    else:
        U = (alpha - (1 - x).root() * endpoint(S - r)[0]) / x.root()
    J = (1 - x).root() + x * U - 1
    return U, J, x * U / 2 - J - x * x / 24


def data(x):
    # All three functions have nonnegative power series in x.
    return [I(a.lo, b.hi) for a, b in zip(endpoint(x.lo), endpoint(x.hi))]


def block(t, y, top):
    # Branches are chosen by the left endpoint of each grid cell.
    near = t.lo >= m(950).lo
    assert not top or near
    s = 1 - t
    u = y * s
    H = minimum(t, s * (1 - y))
    U, J, T = data(t)
    V, K, _ = data(H)
    Z, B, _ = data(u)
    # R denotes H/s, including its limit when t tends to one.
    if top:
        g = (J / U + K / V + B / Z) / (iv(1) / U + iv(1) / V + iv(1) / Z)
        gi = g
        D = (J - g) / U
        E = (g - B) / (y * Z)
    else:
        R = 1 - y if 2 * t.lo >= S else minimum(t / s, 1 - y)
        D = (J - K).pos() / (U + R * V)
        g = K + D * R * V
        gi = B + D * y * Z
        E = D
    d = D / t
    # T is the tail t U_t/2 - J_t - t^2/24.
    b = t * t / 24 * (1 - 4 * d).pos() + T * (1 - 6 * d).pos()
    if near:
        assert (E - m(612) * d).lo >= 0
        C = t * (H / 4 + (E - m(612) * d) * (1 - y) / 2)
    else:
        if t.lo >= m(750).lo:
            W = iv(0)
        else:
            a = 1 - s.root()
            p = (m(750) - 2 * a).pos()
            W = (m(500) - a + p * p / (4 * (a - m(125)))).pos() / (s * s.root())
        C = H * (t / 4 - D * W)
    gap = C - b - H * (m(304) * g - m(75) * H)
    cost = m(183) - m(817) * g + m(320) * (g - gi)
    return [g.hi, b.hi, cost.lo, gap.lo]


def constants():
    # Bound pi/2 using 32 and 33 terms for each arctangent.
    denominators = [(2 * i + 1) * n ** (2 * i + 1) for n in (2, 3) for i in range(33)]
    den = lcm(*denominators)
    lo = 2 * sum(
        (-1) ** i * (den // d)
        for n in (0, 33)
        for i, d in enumerate(denominators[n : n + 32])
    )
    hi = lo + 2 * sum(den // denominators[j] for j in (32, 65))
    assert alpha.lo * den < lo * S <= hi * S < alpha.hi * den
    beta = alpha - 1
    for z, bound in [(700, 82), (900, 130), (950, 149), (970, 170)]:
        t = m(z)
        assert ((beta * t - data(t)[1]) / (1 - t)).hi < m(bound).lo
    t = m(500)
    U, J, _ = data(t)
    assert (t * U / 2 - J).hi < (m(61) / 4).lo
    assert ((t / (1 - t).root() - t * U) / 2).hi < (m(304) / 4).lo
    assert data(m(75))[0].hi < m(1030).lo
    for z, y in [(700, 250), (900, 320), (970, 420)]:
        t = m(z)
        U = data(t)[0]
        w = t * U * U / 3
        assert ((1 - m(y)) * (1 + w + w * w / 2 + w * w * w / 6)).lo > S

    assert data(m(500))[0].hi < m(1112).lo
    assert (beta * beta / alpha).lo > m(207).hi
    assert ((beta - m(500)) / (beta * (1 - iv(1) / alpha))).hi < m(342).lo
    theta = (4 * beta - 1) / 2
    assert ((3 + beta) * theta - m(342)).lo > m(1940).hi
    assert (beta * ((3 + beta) * theta / 2 - 1)).lo > m(82).hi
    assert (theta * beta / 2).lo > m(183).hi


def decimal(n):
    return f"{n // S}.{n % S:015d}"


def table():
    # t indices in units of 1/300, y indices in units of 1/100.
    # Last four entries are the table bounds in units of 1/10000.
    rows = [
        (100, 150, 0, 50, 2650, 160, 380, 23),
        (150, 225, 0, 50, 2660, 160, 380, 34),
        (225, 285, 0, 50, 2610, 90, 430, 38),
        (285, 300, 0, 50, 2440, 50, 540, 240),
        (285, 300, 50, 62, 1530, 0, 570, 77),
    ]
    print("t * 300 | y * 100 | boxes | upper g | upper B | lower S1 | lower S2")
    for left, right, bottom, top, G, B, C, D in rows:
        values = [
            block(box(i, 300), box(j, 100), bottom == 50)
            for i in range(left, right)
            for j in range(bottom, top)
        ]
        g, b, c, d = [f(col) for f, col in zip((max, max, min, min), zip(*values))]
        assert g <= G * (S // 10000) and b <= B * (S // 10000)
        assert c >= C * (S // 10000) and d >= D * (S // 10000)
        assert g <= m(270).lo and b <= m(25).lo and c > m(25).hi and d > 0
        print(
            f"{left}-{right} | {bottom}-{top} | {len(values)} | "
            + " | ".join(map(decimal, (g, b, c, d)))
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    constants()
    table()
