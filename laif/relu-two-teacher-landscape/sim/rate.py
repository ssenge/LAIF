"""Theorem R: closed form of the barrier for two label values against the loss, and the limit of m E[B]/L(0)."""
from math import atan, atan2, exp, fsum, isclose, pi, sqrt

L0 = (1 + 1 / pi) / 2
LIMIT = (pi - 2) / (4 * (pi + 1))


def moment(a, b):
    """Mixed-sign second moment of min(a |x1|, b |x2|)."""
    return (a*a*atan2(b, a) + b*b*atan2(a, b) - a*b) / pi


def kernel_loss(rows):
    # Signed sums of ReLUs, with positive coefficients for the teacher.
    terms = [(1, 0, 1), (0, 1, 1)] + [(x, y, -1) for x, y in rows]
    def product(x, y, u, v):
        cross, dot = abs(x*v - y*u), x*u + y*v
        return cross + (pi - atan2(cross, dot))*dot
    return fsum(c*d*product(x, y, u, v)
                for x, y, c in terms for u, v, d in terms) / (4*pi)


def loss(k, j, m, t):
    # k >= j. The surplus goes from the first to the second axis.
    return (k-j)**2 * moment((1-t)/k, t/(m-j)) / 2


def peak(k, j, m):
    lo, hi = 0., 1.
    A, B = 1/k, 1/(m-j)
    for _ in range(36):
        t = (lo + hi)/2
        a, b = A*(1-t), B*t
        z = a*b/(a*a + b*b)
        if B*b*(atan(a/b)-z) > A*a*(atan(b/a)-z):
            lo = t
        else:
            hi = t
    return loss(k, j, m, (lo+hi)/2)


def check_loss():
    assert isclose(kernel_loss([]), L0)
    assert isclose(moment(1, 1), .5 - 1/pi)
    assert isclose(moment(1, 1)/(4*L0), LIMIT)
    for m, k, j in [(5, 4, 1), (9, 6, 2), (12, 8, 7), (15, 13, 9)]:
        best = peak(k, j, m)
        grid = []
        for i in range(101):
            t = i/100
            a, b = (1-t)/k, t/(m-j)
            rows = [(a+t/j, 0)]*j + [(a, b)]*(k-j)
            rows += [(0, (1-t)/(m-k)+b)]*(m-k)
            grid.append(loss(k, j, m, t))
            assert abs(kernel_loss(rows)-grid[-1]) < 2e-14
        assert .999*best <= max(grid) <= best + 1e-14


def scaled(m):
    # Relative binomial weights from the mode, normalized on the retained band.
    h = m//2
    radius = min(h-1, int(5*sqrt(m)))
    w = [1.]
    for i in range(radius):
        w.append(w[-1]*(h-i)/(h+i+1))
    norm = 2*fsum(w)-1
    counts = range(h-radius, h+radius+1)
    p = {k: w[abs(k-h)]/norm for k in counts}
    val = (2*m/L0)*fsum(p[k]*p[j]*peak(k, j, m)
                         for k in counts for j in range(h-radius, k))
    # Missing event includes constant samples. Endpoint length sums are <= 2.
    err = 16*m*4*exp(-2*(radius+1)**2/m)
    assert err < 1e-9
    return val


if __name__ == "__main__":
    check_loss()
    print(f"limit = {LIMIT:.10f}")
    previous = None
    for m in (64, 256, 1024, 4096):
        value = scaled(m)
        print(f"m = {m:4d}   E[B]/L(0) = {value/m:.10g}   scaled = {value:.10f}")
        assert .5*LIMIT < value < 1.5*LIMIT
        if previous is not None:
            assert abs(value-LIMIT) < abs(previous-LIMIT)
        previous = value
    assert abs(value/LIMIT - 1) < .05
