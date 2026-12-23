"""Integer certificate for Theorem 2 of PROOF_ORTHONORMAL.md.

All scaled integers denote multiples of 1/S. Exact rational
checks use pairs of integers. Importing this module also
checks the common constants and arcsine table needed by Theorem 3.
"""

from fractions import Fraction
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificate")

S = 10**9
gl, gh = 570796326, 570796327  # gamma
Z = 98000000  # (5)
M = 10000
step = S // M
PAIRS = ((0, 1), (0, 2), (1, 2))


# Arithmetic. Negating the numerator before floor division also works
# for a negative divisor in the mass updates of code 2.
def mul(x, y):
    return x * y // S


def up(x, y):
    return -mul(-x, y)


def div(x, y):
    return x * S // y


def ceildiv(x, y):
    return -div(-x, y)


def sq(x):
    return mul(x, x)


def su(x):
    return up(x, x)


def root(x):
    return isqrt(x * S)


def ru(x):
    return root(x) + 1


def check_pi():
    def atan(n):
        return sum(
            Fraction((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(20)
        )

    P = 8 * atan(5) - 2 * atan(239)
    err = Fraction(1, 10**24)
    assert Fraction(8, 41 * 5**41) + Fraction(2, 41 * 239**41) < err
    assert (P - err) * S > S + gl and (P + err) * S < S + gh
    assert Fraction(1571, 1000) ** 2 / 6 < Fraction(412, 1000)
    assert Fraction(1571, 1000) ** 33 * S < factorial(33)
    assert 15 * 1000 < 29 * (1000 - 412)


def sinel(x):
    # Signed Taylor terms through degree 31. See "Integer arithmetic".
    y = x
    term = x
    for i in range(1, 16):
        term = -term * x * x // (S * S * (2 * i) * (2 * i + 1))
        y += term
    return y


def table():
    vals = [0]
    for i in range(1, M):
        lo = vals[-1]
        hi = S + gh
        while hi - lo > 1:
            t = (lo + hi) // 2
            if sinel(t) < i * step:
                lo = t
            else:
                hi = t
        # Bisection only proposes endpoints. Certify the padded bracket
        # inside the increasing range with the full sine error allowance.
        assert hi == lo + 1 and 0 < lo - 5000 < hi + 5000 < S + gl
        assert sinel(lo - 5000) + 30 < i * step < sinel(hi + 5000) - 30
        vals.append(lo)
    vals.append(S + gl)
    return vals


check_pi()
A = table()


# Lower and upper bounds on alpha and phi at nonnegative arguments.
# Both functions increase, so evaluate each at the appropriate endpoint.
def al(x):
    return max(0, A[x // step] - 5000)


def ah(x):
    return A[(x + step - 1) // step] + 5001


def pl(x):
    return max(0, root(S - su(x)) + mul(x, al(x)) - S)


def ph(x):
    return ru(S - sq(x)) + up(x, ah(x)) - S


def constants():
    # Rational checks for (4), the radial bounds, the code 3 shortcut
    # and the last coefficient comparison in Theorem 2.
    f = Fraction
    g = f(57080, 100000)
    assert f(57079, 100000) < f(gl, S) < f(gh, S) < g
    assert g - (1 - g / 4) * (1 - g) / g < -f(7, 100)
    low, high = f(gl, S), f(gh, S)
    assert (3 + high) / (1 + low) < f("2.3")
    assert 2 * high - f(".52") * f("3.5") / (1 + high) < 0
    a, x, y = f(".14"), f(".875"), f(".610")
    assert ah(140000000) < 141000000
    assert (3 * (high - f(".5")) + 6 * high * a * a) / (3 + low) < f(".079")
    assert 1 + f(".079") / low < f("1.17")
    assert f(".5") / high - 2 * f("1.17") * a * a > f(".82")
    assert 0 < 1 - x * x < (y - a * x) ** 2 and y > a * x
    assert (1 + a) ** 2 < f("1.18") ** 2 * (1 - a * a - (a + a * a) ** 2 / (1 - a * a))
    assert f(".82") * f(".132") - f(".066") * f("1.17") * f("1.14") == f(".0202092")
    assert f(".82") * (x * x - y * y) - f(".066") * x * x == f(".27215925")


def scalars():
    # (5), first line. At x=1/sqrt(2), b(x)=P/sqrt(2)-1.
    assert ceildiv(S + gh, root(2 * S)) - S < 112000000
    for i in range(M):
        x = i * step
        y = x + step
        assert up(ru(S - sq(x)), ah(y) - x) < Z

    # (5), third line, and (7) at the vertex of the capped simplex.
    # The companion magnitude s(x) lies between y-1 and y.
    x = 875000000
    y = ru(S - sq(x))
    assert mul(sq(x), div(al(x), x) - ceildiv(ah(y), y)) > 132000000
    assert y < S // 2
    assert mul(x, S - x) + mul(y - 1, S - y) - 2 * (up(x, ah(x)) + up(y, ah(y)) - S) > 0

    def B(t, upper):
        # Bound b(sqrt(t)). Use the series inequalities near zero.
        if not t:
            return 0
        if t < 10000000:
            return up(gh, t) if upper else t // 6
        if upper:
            x = min(S, ru(t))
            return ceildiv(ah(x), x) - S
        x = root(t)
        return div(al(x), x) - S

    passed = skipped = 0

    def box(a, b, c, d):
        nonlocal passed, skipped
        # (5), second line. Retain all p1+p2+p3=1 with p2 <= p3.
        lower = (a, c, max(0, S - b - d))
        upper = (b, d, S - a - c)
        if a + c > S or c > upper[2]:
            skipped += 1
            return
        L = [B(x, False) for x in lower]
        H = [B(x, True) for x in upper]
        # Lower mean and upper pairwise variance of b.
        D = sum(mul(x, y) for x, y in zip(lower, L))
        v = sum(
            up(up(upper[i], upper[j]), su(max(H[i] - L[j], H[j] - L[i])))
            for i, j in PAIRS
        )
        if H[0] - D + up(1180000000, ru(v)) < 33000000:
            passed += 1
            return
        assert b - a + d - c > 1000, (a, b, c, d)
        if b - a > d - c:
            m = (a + b) // 2
            box(a, m, c, d)
            box(m, b, c, d)
        else:
            m = (c + d) // 2
            box(a, b, c, m)
            box(a, b, m, d)

    box(0, su(610000000), 0, S // 2)
    assert (passed, skipped) == (170, 3)
    print(
        f"Scalar mesh cells {M}, simplex boxes {passed} certified, {skipped} infeasible"
    )


def reject(lo, hi, sign):
    """Return the first exclusion code, or None to force subdivision."""
    # Code 1. Bound the Gram determinant from above for the chosen sign.
    a, b, c = lo
    A1, B, C = hi
    if sign > 0:
        det = S - sq(a) - sq(b) - sq(c) + 2 * up(up(A1, B), C)
    else:
        det = S - sq(a) - sq(b) - sq(c) - 2 * mul(mul(a, b), c)
    if det < 0:
        return 1
    low = [al(x) for x in lo]
    high = [ah(x) for x in hi]
    sn = [root(S - su(x)) for x in hi]
    sx = [ru(S - sq(x)) for x in lo]
    p = [pl(x) for x in lo]
    q = [ph(x) for x in hi]
    # Code 2. PAIRS indexes edges by i+j-1. The third vertex is
    # 3-i-j. Its number is distinct in meaning from the edge index.
    rl = [0] * 3
    rh = [2300000000] * 3
    rows = []
    # Alternate the kappa and phi rows of (1).
    # Each tuple is (lower coefficients, upper coefficients, lower RHS, upper RHS).
    for i in range(3):
        L = [gl if i == j else p[i + j - 1] for j in range(3)]
        H = [gh if i == j else q[i + j - 1] for j in range(3)]
        rows.append(([S + x for x in L], [S + x for x in H], 3500000000, 3 * S + gh))
        rows.append((L, H, 500000000, 3 * S + gh))
    # (10), projection onto the other row in both orders. The interval
    # for sign*v-x*y can cross zero, so try both arcsine endpoints.
    for e, (first, second) in enumerate(PAIRS):
        for i, j in ((first, second), (second, first)):
            h = 3 - i - j
            d = i + h - 1
            t = j + h - 1
            L = [0] * 3
            H = [0] * 3
            L[j] = mul(low[e], S - su(hi[e]))
            H[j] = up(high[e], S - sq(lo[e]))
            diff_lo = (lo[t] if sign > 0 else -hi[t]) - up(hi[d], hi[e])
            diff_hi = (hi[t] if sign > 0 else -lo[t]) - mul(lo[d], lo[e])
            L[h] = min(mul(diff_lo, low[d]), mul(diff_lo, high[d]))
            H[h] = max(up(diff_hi, low[d]), up(diff_hi, high[d]))
            rows.append((L, H, -up(Z, sx[e]), up(Z, sx[e])))
    # Precondition the three radial bounds. The choice of multipliers co is
    # arbitrary, but products of these fixed integers must round outwards.
    for i in range(3):
        j = (i + 1) % 3
        k = (i + 2) % 3
        X, Y, Z0 = [S + (p[e] + q[e]) // 2 for e in [i + j - 1, i + k - 1, j + k - 1]]
        P = S + gl
        co = [0] * 3
        co[i] = sq(P) - sq(Z0)
        co[j] = mul(Y, Z0) - mul(X, P)
        co[k] = mul(X, Z0) - mul(Y, P)
        L = []
        H = []
        for t in range(3):
            L.append(
                sum(mul(x, rows[2 * h][1 if x < 0 else 0][t]) for h, x in enumerate(co))
            )
            H.append(
                sum(up(x, rows[2 * h][0 if x < 0 else 1][t]) for h, x in enumerate(co))
            )
        rows.insert(
            6,
            (
                L,
                H,
                sum(mul(x, 3500000000 if x > 0 else 3 * S + gh) for x in co),
                sum(up(x, 3500000000 if x < 0 else 3 * S + gh) for x in co),
            ),
        )
    # Code 2, propagation. Remove the other terms using their lower
    # bounds for the upper constraint and upper bounds for the lower.
    # A negative coefficient reverses the direction upon division.
    for _ in range(5):
        old = rl[:], rh[:]
        for L, H, rhs_lo, rhs_hi in rows:
            mn = [mul(x, r if x >= 0 else R) for x, r, R in zip(L, rl, rh)]
            mx = [up(x, R if x >= 0 else r) for x, r, R in zip(H, rl, rh)]
            s = sum(mn)
            t = sum(mx)
            if s > rhs_hi or t < rhs_lo:
                return 2
            for i in range(3):
                if L[i] > 0:
                    rh[i] = min(rh[i], ceildiv(rhs_hi - s + mn[i], L[i]))
                if H[i] > 0:
                    rl[i] = max(rl[i], div(rhs_lo - t + mx[i], H[i]))
                if L[i] < 0:
                    rl[i] = max(rl[i], div(rhs_hi - s + mn[i], L[i]))
                if H[i] < 0:
                    rh[i] = min(rh[i], ceildiv(rhs_lo - t + mx[i], H[i]))
                if rl[i] > rh[i]:
                    return 2
        if old == (rl, rh):
            break
    detlo = (
        S
        - su(A1)
        - su(B)
        - su(C)
        + (2 * mul(mul(a, b), c) if sign > 0 else -2 * up(up(A1, B), C))
    )
    # (10), normal projection. A nonpositive lower determinant gives no test.
    # sx[2-j] bounds the sine of the angle opposite vertex j from above.
    if detlo > 0:
        for e, (first, second) in enumerate(PAIRS):
            for i, j in ((first, second), (second, first)):
                if mul(mul(rl[j], low[e]), root(detlo)) > up(Z, sx[2 - j]):
                    return 2
    # Code 3, (11). The normal to u3 and u1+u2 gives upper bounds
    # w and g even in boxes touching a=1. coeff and coeff3 multiply
    # r1+r2 and r3, respectively. First try the bound on total mass.
    w = (S - a + 1) // 2
    g = ru(ceildiv(S - a, 4 * (S + a)))
    l1 = mul(mul(a, low[0]), S - w)
    K = up(su(S + A1), g) - l1
    coeff = K + max(K, up(S + gh, w) - low[0] + up(2 * (S + A1), g))
    coeff3 = 2 * max(
        up(su(B), g) - mul(mul(b, low[1]), S - w),
        up(su(C), g) - mul(mul(c, low[2]), S - w),
    )
    if max(coeff, coeff3) < -520000000:
        return 3
    # (12). Bound the pair mass directly from the first phi row.
    # Its lower endpoint is useful when the pair coefficient is negative.
    r12 = max(sum(rl[:2]), div(500000000 - up(rh[2], q[1]), gh))
    if (
        2 * gh
        + up(coeff, r12 if coeff < 0 else sum(rh[:2]))
        + up(coeff3, (rl if coeff3 < 0 else rh)[2])
        < 0
    ):
        return 3
    # Codes 4 to 6. With the normal to u2 and u3, w now bounds t1^2.
    # Use (9) for diagonal upper bounds and (3) for signed mixed lower
    # bounds. Skip these tests when a denominator could vanish.
    if min(sn) > 0:
        w = min(S - sq(a), ceildiv(det, S - su(C)))
        h = [gh + max(0, up(w, up(S + gh, rh[0]) - gh)), gh, gh]
        off = low[:]
        for e, (i, j) in enumerate(PAIRS):
            val = mul(lo[e], low[e])
            if i == 0:
                v = ceildiv(w, sn[e])
                off[e] -= up(hi[e], v)
                t = up(su(hi[e]), v) - mul(S - w, val)
                h[i] += up(t, rh[j] if t > 0 else rl[j])
                t = v - val
                h[j] += up(t, rh[i] if t > 0 else rl[i])
            else:
                h[i] -= mul(val, rl[j])
                h[j] -= mul(val, rl[i])
        # Code 4. A negative diagonal contradicts positive semidefiniteness.
        if min(h) < 0:
            return 4
        # Code 5. Nonnegative diagonal upper bounds can be multiplied.
        # Only square a strictly positive signed lower bound.
        for e, (i, j) in enumerate(PAIRS):
            if off[e] > 0 and up(h[i], h[j]) < mul(sq(off[e]), mul(rl[i], rl[j])):
                return 5
        # Code 6. The signed square roots of the masses give three
        # negative mixed terms. Round their magnitudes down.
        if sign < 0 and min(off) > 0:
            if sum(h) < 2 * sum(
                mul(off[e], root(mul(rl[i], rl[j]))) for e, (i, j) in enumerate(PAIRS)
            ):
                return 6
    return None


def gram():
    counts = [0] * 6

    def visit(lo, hi, sign):
        # Intersect with a >= b >= c. Skip only a strictly empty box.
        a, b, c = lo
        A, B, C = hi
        lo = (max(a, b, c), max(b, c), c)
        hi = (A, min(A, B), min(A, B, C))
        if min(y - x for x, y in zip(lo, hi)) < 0:
            return
        code = reject(lo, hi, sign)
        if code is not None:
            counts[code - 1] += 1
            return
        # Bisect a widest edge, breaking ties by larger index. Exhaustion
        # of the width budget is a failure, never an exclusion.
        width, i = max((y - x, i) for i, (x, y) in enumerate(zip(lo, hi)))
        assert width > 2000, (lo, hi, sign, counts)
        t = (lo[i] + hi[i]) // 2
        visit(lo, hi[:i] + (t,) + hi[i + 1 :], sign)
        visit(lo[:i] + (t,) + lo[i + 1 :], hi, sign)

    for sign, expected in [
        (-1, [39, 147, 18, 64, 83, 67]),
        (1, [48, 200, 40, 90, 83, 67]),
    ]:
        visit((140000000, 0, 0), (S, S, S), sign)
        print(
            f"Gram through sign {sign:+d}, codes 1 to 6 {counts}, total {sum(counts)}"
        )
        assert counts == expected


if __name__ == "__main__":
    constants()
    scalars()
    gram()
    print("passed")
