"""Computes bounds for the scalar constants, interpolation coefficients and spherical polynomial."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, floor, isqrt


@lru_cache(maxsize=None)
def degree(k, sigma):
    # Decimal.ln is correctly rounded to nearest. Enclose each logarithm
    # separately, then perform the subtraction and ceiling in rationals.
    H = k / sigma
    with localcontext() as ctx:
        ctx.prec = 100

        def log_bounds(n):
            if n == 1:
                return F(0), F(0)
            x = Decimal(n).ln()
            return F(x.next_minus()), F(x.next_plus())

        a, b = log_bounds(H.numerator)
        c, d = log_bounds(H.denominator)
    lo = ceil(256 * (1 + a - d) / sigma**2)
    hi = ceil(256 * (1 + b - c) / sigma**2)
    assert lo == hi
    return 2 * lo


def fixed_constants():
    # 25/8 < pi < 22/7 and 8/3 < e < 68/25.
    assert F(3, 4)**2 < F(7, 11) < F(4, 5)**2
    assert F(8, 3)**32 > 1024 * 514**3
    assert 2 * F(22, 7) < F(13, 5)**2
    assert F(13, 5)**2 * F(68, 25) < 25
    assert 4 * F(13, 5) * F(68, 25)**6 * F(8, 7) < 5000
    assert 32**2 * 5 < 80**2
    assert F(5, 3)**2 < 3 and 80 < 10**6 * F(5, 3) * F(9, 16) / 10000
    assert F(1, 2) < F(3, 4)**2  # dyadic ratio
    assert F(1, 5) * F(1, 2) * (F(3, 4) - F(1, 4)) == F(1, 20)
    assert F(1, 5) * F(1, 6) * F(15, 16) == F(1, 32)
    assert F(3, 2)**2 >= 2 and 4 * (1 + F(3, 2)) + 1 <= 16
    for n in (2, 4, 8, 32, 512, 2048, 8192):
        ratio = F((n - 1)**2 * 2**n, comb(n, n // 2))
        assert ratio <= (n - 1)**2 * (n + 1)
        assert ratio * F(16, 9) <= 4 * n**4


def scalar_bounds(k, sigma, amin, amax):
    assert 0 < sigma <= 1 and 0 < amin <= amax
    H, W, small = k / sigma, 1 + k * amax, min(F(1), amin)
    n = degree(k, sigma)
    assert 512 <= n <= 514 * H**3 and n % 2 == 0
    # (A), using exp(-n sigma^2/16) <= (e H)^-32.
    assert 2 * (n - 3) >= n and n <= 512 * H / sigma**2 + 2
    omega = (F(3, 8) / H)**32
    assert k * n**3 * omega <= 514**3 * H**10 * omega <= F(1, 1024)
    contraction = k * (1 + n) * omega
    assert contraction <= F(1, 512 * n**2)
    error = contraction / (1 - contraction)
    assert 1 + error <= 2 and error <= F(1, 256 * n**2)
    assert n**2 * (error + 2 * k * omega) <= F(1, 64)
    assert F(22, 7)**2 / 512 < F(1, 2) <= 1 - 2 * k * omega
    assert (n - 1)**2 * (n + 1) * F(16, 9) <= 4 * n**4
    assert F(4, 3) + 4 * k * n**2 <= 8 * k * n**2

    # Monotone upper bounds for all costs, lower bounds for the cutoffs.
    root_k = isqrt(k - 1) + 1
    mu = F(4, 5)
    ts, h = sigma / (20000 * k), sigma / (32 * k)
    assert 2 * k * ts / sigma == F(1, 10000)
    assert 2 * k * h / sigma == F(1, 16)
    assert 20 / h + 32 / h**2 <= 60 / h**2
    inv_nu = 60 * root_k / h**2
    cm, ct = 16 * k * n**2, 4 * k * 10**6
    cb = (1 + mu * cm) * inv_nu
    cq = 6 * mu**2 * ct * root_k * cb
    inv_b = max(1 / ts, 4 * cq**2)
    assert 4 * cq**2 <= inv_b and 1 / inv_b <= ts
    d0 = cb + cm * (1 + inv_b**2)
    delta = min(F(1), amin / (2 * d0))
    assert 2 * d0 * delta <= amin
    cd = (inv_b**2 + 4) * cm + 2 * k * d0
    assert cd <= (4 + 2 * k) * d0 <= 6 * k * d0
    for cost, i, j in ((ct, 22, 1), (cm, 23, 7), (inv_nu, 16, 3),
                       (cb, 40, 10), (cq, 65, 12), (inv_b, 132, 24),
                       (d0, 289, 55), (cd, 292, 56)):
        assert cost <= 2**i * H**j, (k, sigma, i, j)
    eps = small**2 / (2**584 * H**110)
    c_squared = 1 / (2**304 * H**56 * W)
    eta = 1 / (1024 * W**2)
    assert delta >= small / (2**290 * H**55)
    assert 8 * eps <= delta**2 and 2 * eps <= 1
    # Fourth powers eliminate both radicals in c_L and c.
    cl_fourth = 1 / (2 * cd**2)
    assert cl_fourth >= 1 / (2**588 * H**112)
    assert c_squared**2 * 16**4 * W**2 <= cl_fourth
    assert min(F(1), 1 / amax) / (2 * k) <= 1 / W <= 1

    S = k * amax + F(4, 3)
    B = 8 * W
    assert S <= W + 1 <= 2 * W
    for tau, rho in ((F(1), F(0)), (F(1, 2), F(1, 2))):
        y = 1 + rho * (S + k * amax)
        assert y <= 2 * W and S + y**2 <= (4 * W)**2
        mass = B**2 + k * amax
        db = B + rho * mass
        assert mass <= 65 * W**2 and 4 * rho * db <= 81 * W**2
        assert (1 + 2 * rho * B)**2 <= 81 * W**2
        lip = 12 * tau**2 * mass + (1 + 2 * rho * B)**2 + 4 * rho * db
        assert lip <= 942 * W**2 and eta * lip <= 1
        assert 2 * (tau**2 + rho) <= 3 and 6 * eta <= 1
        assert 4 * W > eta and 18 * eta**2 * W <= (4 * W - eta)**2
        assert eta * 1024 * W**2 == 1
        assert eta * (4 * k * amax + 1 + 4 * rho**2 * k * amax) <= 1


def power_bounds(x, n, scale):
    # Fixed-point interval exponentiation with directed integer division.
    a = floor(abs(x) * scale)
    b = ceil(abs(x) * scale)
    lo = hi = scale
    negative = x < 0 and n % 2
    while n:
        if n & 1:
            lo, hi = lo * a // scale, -(-hi * b // scale)
        a, b = a * a // scale, -(-b * b // scale)
        n //= 2
    if negative:
        lo, hi = -hi, -lo
    return F(lo, scale), F(hi, scale)


def unit(t):
    return (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)


def tangent(u):
    return -u[1], u[0]


def rotate(u, t):
    x, y = unit(t)
    return u[0]*x - u[1]*y, u[1]*x + u[0]*y


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def jets(teachers, u, n, scale):
    # Each column gives value and angular derivative for v=e or v=e_perp.
    # Enclose entries by midpoint and absolute error.
    values, slopes = [], []
    for e in teachers:
        x, dx = dot(e, u), dot(e, tangent(u))
        lo, hi = power_bounds(x, n - 2, scale)
        for v in (e, tangent(e)):
            y, dy = dot(v, u), dot(v, tangent(u))
            for row, factor in ((values, x*y), (slopes, (n-1)*dx*y + x*dy)):
                row.append(((lo+hi)*factor/2, (hi-lo)*abs(factor)/2))
    return values, slopes


def interpolation(teachers, sigma):
    k = len(teachers)
    assert all(dot(u, u) == 1 for u in teachers)
    assert all(1 - dot(u, v)**2 >= sigma**2
               for i, u in enumerate(teachers) for v in teachers[:i])
    n = degree(k, sigma)
    scale = 1 << (640 * (1 + ceil(k / sigma).bit_length()))
    matrix = [row for e in teachers for row in jets(teachers, e, n, scale)]
    # Bound K in the coordinate infinity norm and enclose h = h0 - K h0
    # plus the tail of the inverse series. Convert back to block sums.
    K = [[(x - int(i == j), err) for j, (x, err) in enumerate(row)]
         for i, row in enumerate(matrix)]
    norm = max(sum(abs(x) + err for x, err in row) for row in K)
    assert 2 * norm <= F(1, 512 * n**2)
    tail = norm**2 / (1 - norm)
    coeff = []
    for i, row in enumerate(K):
        centre = int(i % 2 == 0) - sum(x for x, _ in row[::2])
        radius = tail + sum(err for _, err in row[::2])
        coeff.append((centre, radius))
    for (a, da), (b, db) in zip(coeff[::2], coeff[1::2]):
        assert abs(a) + da + abs(b) + db <= 2
        assert abs(a - 1) + da + abs(b) + db <= F(1, 256 * n**2)

    def evaluate(row):
        centre = sum(x*y for (x, _), (y, _) in zip(row, coeff))
        radius = sum(abs(x)*dy + (abs(y)+dy)*dx
                     for (x, dx), (y, dy) in zip(row, coeff))
        return centre, radius

    regions = set()
    for e in teachers:
        for sign in (-1, 1):
            base = (sign*e[0], sign*e[1])
            for row, target in zip(jets(teachers, base, n, scale), (1, 0)):
                value, err = evaluate(row)
                assert abs(value - target) <= err < F(1, 10**60)
        for t in (sigma/10**20, F(1, n), F(1, isqrt(n)), sigma/9,
                  sigma/4, sigma/3, sigma/2, F(1, 2), F(1)):
            for offset in (-t, t):
                u = rotate(e, offset)
                dist2 = min(1 - dot(u, v)**2 for v in teachers)
                if dist2 == 0:
                    continue
                regions.add(dist2 < sigma**2 / 4)
                row, _ = jets(teachers, u, n, scale)
                value, err = evaluate(row)
                assert 1 - value - err >= dist2 / 2, (k, sigma, offset)
    assert regions == {False, True}


def main():
    fixed_constants()
    lengths = [F(10)**i for i in (-60, -12, -1, 0, 1, 12, 60)]
    for k in (1, 2, 3, 7, 16, 101, 4096, 10**6, 10**12):
        for m in ((1,) if k == 1 else (1, 2, 3, 10, 10**3, 10**10, 10**30)):
            for i, amin in enumerate(lengths):
                for amax in lengths[i:]:
                    scalar_bounds(k, F(1, m), amin, amax)
    e = unit(F(0))
    interpolation([e], F(1))
    for m in (8, 101, 10**3, 10**5):
        v = unit(F(1, m))
        interpolation([e, v], v[1])
        interpolation([e, (-v[0], -v[1]), unit(F(-1, m))], v[1])


if __name__ == "__main__":
    main()
