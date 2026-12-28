"""Exact positivity certificates for BLOCKS.md (sympy, integer polynomials).

usage: block_ratio.py M3 | U3 | M4 | U [first [last]]      (without argument: everything)

  M3, M4  inequality (8) for b = 3 and b = 4
  U3      the two conditions of Section 5.1 for b = 3
  U       the two conditions of Section 5.2 for all b >= 4

gamma = 1/(1+h) with h >= 0. The occupancies are written as sums of variables >= 0, one region for each order of
the occupancies. Each quantity is a fraction whose denominator is a product of polynomials with positive
coefficients. A certificate is accepted if the numerator has only positive coefficients and a constant term > 0.
"""
import itertools
import sys

from sympy import ZZ
from sympy.polys.rings import ring

RING, *G = ring("v0:7,h", ZZ)
ONE, H1 = RING(1), G[7] + 1
FACTORS = {}


def poly(x):
    return ONE * x if isinstance(x, int) else x


def constant(p):
    return p.get((0,) * 8, 0)


def all_positive(p):
    return len(p) > 0 and min(p.values()) > 0 and constant(p) > 0


class Frac:
    """n divided by the product of the factors in d (name -> exponent)."""

    def __init__(self, n, d=()):
        self.n, self.d = poly(n), dict(d)

    def __add__(self, o):
        o = o if isinstance(o, Frac) else Frac(o)
        d = dict(self.d)
        for f, e in o.d.items():
            d[f] = max(d.get(f, 0), e)

        def lift(q):
            n = q.n
            for f, e in d.items():
                n = n * FACTORS[f] ** (e - q.d.get(f, 0))
            return n

        return Frac(lift(self) + lift(o), d)

    __radd__ = __add__

    def __neg__(self):
        return Frac(-self.n, self.d)

    def __sub__(self, o):
        return self + (-o if isinstance(o, Frac) else Frac(-poly(o)))

    def __rsub__(self, o):
        return Frac(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Frac) else Frac(o)
        d = dict(self.d)
        for f, e in o.d.items():
            d[f] = d.get(f, 0) + e
        nums = []
        for n in (self.n, o.n):                      # cancel a numerator that is one of the factors
            k = str(n)
            if d.get(k, 0):
                d[k] -= 1
                n = ONE
            nums.append(n)
        return Frac(nums[0] * nums[1], {f: e for f, e in d.items() if e})

    __rmul__ = __mul__


def inv(p):
    p = poly(p)
    assert all_positive(p)
    FACTORS[str(p)] = p
    return Frac(1, {str(p): 1})


def at_least(x, y):
    """x >= y on the whole region; the regions are chosen so that this is decided by the signs."""
    d = poly(x) - poly(y)
    if all(c >= 0 for c in d.values()):
        return True
    assert all(c <= 0 for c in d.values())
    return False


def accept(name, q):
    assert all_positive(q.n), name
    print(name, "ok,", len(q.n), "terms", flush=True)


GAMMA = inv(H1)


def functions(n, m, j):
    big = lambda s: n * H1 - s                       # (1+h) D_s
    D = lambda s: Frac(big(s)) * GAMMA
    iD = lambda s: Frac(H1) * inv(big(s))
    d = lambda x: x * D(x - 1)
    p = lambda x: (m - x) * iD(x)
    P = lambda x: p(x) * iD(x)
    z = lambda x: d(x) * D(x - 1)
    phi = lambda x: (m - x) * (j - GAMMA * x) * iD(x)
    Dk = lambda k: j * ((n - 1) - GAMMA * (m - 1)) - (1 - GAMMA) * sum(poly(x) * (m - x) for x in k)
    return D, iD, d, p, P, z, phi, Dk


def small_b(which, a, c, m, o, name):
    n, j = m * (len(o) + 2), a + c + 1 + sum(o)
    D, iD, d, p, P, z, phi, Dk = functions(n, m, j)
    k, k1 = [a + 1, c] + o, [a, c + 1] + o
    delta = lambda f: f(a + 1) + f(c) - f(a) - f(c + 1)
    others = [(x, y) for u, x in enumerate(o) for w, y in enumerate(o) if u != w]
    if which == "M":
        R = lambda s, t: D(s) * iD(t) if at_least(t, s) else Frac(1)
        B = delta(p)
        up = Dk(k1) - Dk(k) + d(a+1)*p(c) + d(c)*p(a+1) - d(a)*p(c+1) - d(c+1)*p(a)
        N = Dk(k) - d(a+1)*p(c) - d(c)*p(a+1)
        S = phi(a+1) + phi(c)
        for x in o:
            up = up + d(x)*B*R(x-1, a) + 2*(c-a)*GAMMA*p(x)*R(c, x)
            N = N - d(a+1)*p(x)*R(c, x) - d(c)*p(x)*R(c-1, x) - d(x)*p(a+1)*R(x-1, a+1) - d(x)*p(c)*R(x-1, a)
            S = S + phi(x)*R(c, x)
        for x, y in others:
            N = N - d(x)*p(y)*R(x-1, y)
        accept(name, B*(n-j)*N - up*S)
        return
    r = lambda s, t: D(t) * iD(s) if at_least(t, s) else Frac(1)
    F = lambda x: phi(x) * iD(x)
    base = Dk(k1) - Dk(k) + z(a+1)*P(c) + z(c)*P(a+1) - z(a)*P(c+1) - z(c+1)*P(a)
    N = Dk(k) - z(a+1)*P(c) - z(c)*P(a+1)
    S = F(a+1) + F(c)
    for x in o:
        base = base + z(x)*r(x-1, a)*delta(P) + P(x)*r(c, x)*delta(z)
        N = N - z(a+1)*P(x)*r(c, x) - z(c)*P(x)*r(c-1, x) - z(x)*P(a+1)*r(x-1, a+1) - z(x)*P(c)*r(x-1, a)
        S = S + F(x)*r(c, x)
    accept(name + " base", base)
    accept(name + " full", base*S + delta(F)*N)


def all_b(a, c, m, n, j, y, name):
    """Section 5.2; j may be a fraction, y+1 is the largest possible occupancy."""
    D, iD, d, p, P, z, _, _ = functions(n, m, 0)
    j = j if isinstance(j, Frac) else Frac(j)
    delta = lambda f: f(a + 1) + f(c) - f(a) - f(c + 1)
    X, i, y, rest = j - (a + c + 1), inv(n), poly(y), n - j
    base = 2*(c-a)*(1 - GAMMA) + z(a+1)*P(c) + z(c)*P(a+1) - z(a)*P(c+1) - z(c+1)*P(a)
    base = base + ((n - 2*m) - X)*delta(z)*i*i + X*D(m-1)*D(m-1)*delta(P)
    M = y*GAMMA*i * D(y)*i * D(y+1)*i
    Y0 = (j - 1)*i + rest*(Frac(H1)*inv(n*H1 - m))*M
    accept(name + " base", base)
    accept(name + " full", base*rest - n*n*n*((delta(P)*rest - delta(p))*Y0))


def regions(b):
    """Occupancies o_1 <= ... <= o_(b-2) of the other blocks, by position:
    0: o <= a,  1: o = a+1 < c,  2: a+2 <= o <= c-1,  3: o = c,  4: o > c.  tight: c = a+1."""
    N = b - 2
    for tight in (True, False):
        for K in itertools.combinations_with_replacement(range(5), N):
            if tight and (1 in K or 2 in K):
                continue
            for eq in itertools.product((0, 1), repeat=N - 1):      # neighbours equal or at least 1 apart
                if any(e and K[u] != K[u+1] for u, e in enumerate(eq)):
                    continue
                if any(not e and K[u] == K[u+1] and K[u] in (1, 3) for u, e in enumerate(eq)):
                    continue
                var, o = iter(G), []

                def place(kind, start):
                    last = None
                    for u in range(N):
                        if K[u] == kind:
                            if last is None:
                                last = start + next(var)
                            elif not eq[u-1]:
                                last = last + 1 + next(var)
                            o.append(last)
                    return last

                q = place(0, 0 * ONE)
                a = (0 * ONE if q is None else q) + next(var)
                o += [a + 1] * K.count(1)
                if tight:
                    c = a + 1
                else:
                    q = place(2, a + 2)
                    c = (a + 2 if q is None else q + 1) + next(var)
                o += [c] * K.count(3)
                q = place(4, c + 1)
                m = (c + 1 if q is None else q) + next(var)
                yield "%s%s%s" % ("c=a+1 " if tight else "c>a+1 ", K, eq), a, c, m, list(o)


def large_b():
    """Section 5.2, n = 4m + v4, four cases for j; s/(1+s) with s = v5 runs through [0,1)."""
    v = G
    part = lambda length: Frac(length) * v[5] * inv(1 + v[5])
    a = v[0]
    c = a + 1 + v[1]
    j = a + c + 1 + v[2]
    m = j + v[3]
    yield a, c, m, 4*m + v[4], j, j - 1, "j <= m"
    m = a + c + 1 + v[2]
    n = 4*m + v[4]
    yield a, c, m, n, m + part(n - 2*m - v[2]), m - 1, "a+c+1 <= m <= j"
    m = c + 1 + v[2]
    n = 4*m + v[4]
    yield a, c, m, n, a + c + 1 + n - 2*m, m - 1, "largest j"
    a = v[2] + v[3]
    c = a + 1 + v[1]
    m = c + 1 + v[2]
    n = 4*m + v[4]
    yield a, c, m, n, (a + c + 1) + part(n - 2*m), m - 1, "a+c+1 >= m"


if __name__ == "__main__":
    parts = [sys.argv[1]] if len(sys.argv) > 1 else ["M3", "U3", "U", "M4"]
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    last = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    for part_name in parts:
        cases = list(large_b()) if part_name == "U" else list(regions(int(part_name[1])))
        for i, case in enumerate(cases):
            if first <= i <= last:
                if part_name == "U":
                    all_b(*case)
                else:
                    small_b(part_name[0], *case[1:], "%s %d/%d %s" % (part_name, i + 1, len(cases), case[0]))
    print("all certificates hold:", ", ".join(parts))
