"""Interval certificate for Theorem 3 of PROOF_ORTHONORMAL.md."""

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificate")

from certify_orthonormal import S, gl, gh, root, ru, div, ceildiv, al, ah


class Interval:
    """Closed interval in units of 1/S. A domain failure forces bisection."""

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi
        assert lo <= hi

    def __add__(x, y):
        return Interval(x.lo + y.lo, x.hi + y.hi)

    def __neg__(x):
        return Interval(-x.hi, -x.lo)

    def __mul__(x, y):
        p = [a * b for a in (x.lo, x.hi) for b in (y.lo, y.hi)]
        return Interval(min(p) // S, -(-max(p) // S))

    def inv(x):
        if x.lo <= 0:
            raise ValueError()
        return Interval(div(S, x.hi), ceildiv(S, x.lo))

    def sqrt(x):
        if x.lo <= 0:
            raise ValueError()
        return Interval(root(x.lo), ru(x.hi))

    def asin(x):
        if max(-x.lo, x.hi) >= S:
            raise ValueError()
        return Interval(
            al(x.lo) if x.lo >= 0 else -ah(-x.lo), ah(x.hi) if x.hi >= 0 else -al(-x.hi)
        )

    def sign(x):
        return int(x.lo > 0) - int(x.hi < 0)


def const(n):
    return Interval(n * S, n * S)


class Dual:
    """Intervals for a value and its derivative with respect to the chart parameter."""

    def __init__(self, v, g=const(0)):
        self.v = v
        self.g = g

    def __add__(x, y):
        return Dual(x.v + y.v, x.g + y.g)

    def __neg__(x):
        return Dual(-x.v, -x.g)

    def __sub__(x, y):
        return x + -y

    def __mul__(x, y):
        return Dual(x.v * y.v, x.g * y.v + x.v * y.g)

    def inv(x):
        t = x.v.inv()
        return Dual(t, -t * t * x.g)

    def __truediv__(x, y):
        return x * y.inv()

    def sqrt(x):
        t = x.v.sqrt()
        return Dual(t, x.g * (const(2) * t).inv())

    def asin(x):
        return Dual(x.v.asin(), x.g * (const(1) + (-x.v) * x.v).sqrt().inv())


def equation(k, rev, lo, hi):
    # (13). Differentiate the full expression, including the radial scale.
    t = Dual(Interval(lo, hi), const(1))
    one = Dual(const(1))
    n = Dual(const(k - 1))
    p, q = (t, one) if rev else (one, t)
    norm = (p * p + n * q * q).sqrt()
    a = p / norm
    b = q / norm
    c = ((n - one) * q * q - Dual(const(2)) * p * q) / (norm * norm)

    def kap(z):
        return (one - z * z).sqrt() + z * z.asin()

    r = (kap(a) + n * kap(b)) / (Dual(Interval(S + gl, S + gh)) + n * kap(c))
    return (q * a.asin() - p * b.asin()) * norm / (p + q) - r * c.asin() * (p - n * q)


def rotation(k, rev, lo, hi):
    # (6) divided by r. Only values are needed for this sign test.
    t = Dual(Interval(lo, hi))
    one = Dual(const(1))
    p, q = (t, one) if rev else (one, t)
    norm = (p * p + Dual(const(k - 1)) * q * q).sqrt()
    a = p / norm
    b = q / norm

    # Apply the skew map once for velocity, twice for acceleration.
    def times(x):
        return [sum(x[1:], Dual(const(0)))] + [-x[0]] * (k - 1)

    result = Dual(const(0))
    for i in range(k):
        u = [a if i == j else -b for j in range(k)]
        v = times(u)
        w = times(v)
        for x, y, z in zip(u, v, w):
            result = (
                result + (one / (one - x * x).sqrt() - one) * y * y + (x.asin() - x) * z
            )
    return result.v.lo > 0


def count(k, rev):
    roots = []
    # Terminal boxes in order: value excludes zero, monotone without a
    # zero, unique zero with strictly positive attraction curvature.
    counts = [0, 0, 0]

    def visit(lo, hi):
        try:
            v = equation(k, rev, lo, hi)
            if v.v.sign():
                counts[0] += 1
                return
            if v.g.sign():
                left = equation(k, rev, lo, lo).v.sign()
                right = equation(k, rev, hi, hi).v.sign()
                if left * right > 0:
                    counts[1] += 1
                    return
                if left * right < 0 and rotation(k, rev, lo, hi):
                    roots.append((lo, hi))
                    counts[2] += 1
                    return
        except ValueError:
            # An interval can be too wide for a reciprocal, square root
            # or arcsine. Both children still have to be certified.
            pass
        assert hi - lo > 1, (k, rev, lo, hi)
        t = (lo + hi) // 2
        visit(lo, t)
        visit(t, hi)

    # Chart coverage in Theorem 3. Keep ratio one interior for k=4.
    end = (960000000 if rev else 1050000000) if k == 4 else S
    visit(0 if rev else S // (k - 1), end)
    return roots, counts


if __name__ == "__main__":
    assert 960000000 * 1050000000 > S * S
    totals = [0, 0, 0]
    for k in range(3, 9):
        x, f = count(k, False)
        y, b = count(k, True)
        # Rule out double counting in the overlap and check that all
        # isolators lie above the excluded lower range of q/p.
        assert (len(x), len(y)) == ((1, 1) if k == 3 else (2, 0))
        assert all(lo * (k - 1) > S for lo, hi in x)
        assert all(0 < lo < hi < S for lo, hi in y)
        if k == 4:
            assert x[1][0] < S < x[1][1]
        else:
            assert all(hi < S for lo, hi in x)
        totals = [t + i + j for t, i, j in zip(totals, f, b)]
        print(f"k={k} forward {x} reverse {y}")
    assert totals == [81, 50, 12]
    print(f"Boxes by value, monotonicity, root {totals}, total {sum(totals)}")
    print("passed")
