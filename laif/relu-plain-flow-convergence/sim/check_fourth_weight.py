"""Integer verification of the numerical statements in PROOF_FOURTH_WEIGHT.md.

Reads check_fourth_weight.json (boxes and nonnegative integer multipliers), which lies beside this file.
Only the standard library is used. An enclosure is a pair (lo, hi) of integers in units of 2^-70,
rounded outward. J and U are functions of the squared variable. Every failed test raises Rejected.
Equation numbers refer to PROOF_FOURTH_WEIGHT.md.
"""
import json, os
from fractions import Fraction
from math import isqrt


class Rejected(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Rejected(message)


S = 1 << 70                 # unit of the enclosures
N = 200                     # mesh 1/N for b, tau_j and the source squares
C = 1000                    # c is given in units 1/C
M = 100000                  # multipliers are integers divided by M
GRID = 1 << 20              # mesh of the energy part
CUT = GRID // 3             # largest s in the energy part
GAP = (193, 10000)          # the threshold .0193

# The ranges. Intervals for b, tau_1, tau_2, tau_3 in units 1/N, then c in units 1/C.
# Sign cases are numbered 4 s_1 + 2 s_2 + s_3.
ENERGY = (0, CUT) * 3
PARTS = (
    ('away', (0, 10, 0, 198, 0, N, 0, N, -3050, 163), (0, 2, 3, 4, 6, 7)),
    ('away_nonnegative', (0, 10, 198, 199, 0, N, 0, N, -3050, 163), (3, 7)),
    ('pole_mixed', (0, 10, 198, 199, 0, N, 0, N, -3050, 163), (0, 1, 2, 4, 5, 6)),
    ('pole', (0, 10, 199, 200, 0, N, 0, N, -3050, 163), tuple(range(8))),
)


# ---------------------------------------------------------------- arithmetic
def iv(p, q=1):
    return (p * S // q, -((-p * S) // q))


def add(*v):
    return (sum(x[0] for x in v), sum(x[1] for x in v))


def neg(x):
    return (-x[1], -x[0])


def mul(x, y):
    v = [a * b for a in x for b in y]
    return (min(v) // S, -((-max(v)) // S))


def scale(x, p, q=1):
    v = (x[0] * p, x[1] * p)
    return (min(v) // q, -((-max(v)) // q))


def div(x, y):
    need(x[0] >= 0 and y[0] > 0, 'division')
    return (x[0] * S // y[1], -((-x[1] * S) // y[0]))


def root(p, q):
    r = isqrt(p * S * S // q)
    return (r, r + 1)


def arctan_inverse(n):
    lo = hi = 0
    for k in range(60):
        t = iv(1, (2 * k + 1) * n ** (2 * k + 1))
        if k % 2:
            lo -= t[1]
            hi -= t[0]
        else:
            lo += t[0]
            hi += t[1]
    e = S // n ** 121 + 1
    return (lo - e, hi + e)


ONE = (S, S)
ZERO = (0, 0)
ALPHA = add(scale(arctan_inverse(2), 2), scale(arctan_inverse(3), 2))
BETA = add(ALPHA, neg(ONE))
LAMBDA = scale(BETA, 4)
K0 = div(ALPHA, BETA)
L0 = add(scale(K0, 1, 2), neg(ONE))


def series(p, q):
    """U(p/q) for p/q <= 1/2; ratios of consecutive terms are at most 1/2"""
    lo = hi = 0
    t = ONE
    for m in range(80):
        lo += t[0] // (2 * m + 1)
        hi += -(-t[1] // (2 * m + 1))
        t = scale(t, (2 * m + 1) * p, (2 * m + 2) * q)
    return (lo, hi + 2 * t[1] + 2)


MEMO = {}


def UJ(p, q):
    """enclosures of U and J at the squared variable p/q"""
    if (p, q) not in MEMO:
        if 2 * p <= q:
            u = series(p, q)
        else:
            u = div(add(ALPHA, neg(mul(root(q - p, q), series(q - p, q)))), root(p, q))
        MEMO[p, q] = (u, add(root(q - p, q), scale(u, p, q), neg(ONE)))
    return MEMO[p, q]


# ---------------------------------------------------------------- the bounds W, P, B of (20) to (22), at s = p/q
def W(p, q):
    if p == 0:
        return ZERO
    r, u = root(q - p, q), root(p, q)
    theta = mul(u, UJ(p, q)[0])
    d = add(ONE, neg(r))
    d2 = mul(d, d)
    return add(scale(mul(ALPHA, mul(d2, d2)), q, 4 * (q - p)), scale(theta, 4 * q + p, 4 * q),
               mul(u, r), div(scale(u, p, 4 * q), r), scale(u, -2))


def P(p, q):
    if p == 0:
        return ZERO
    t = q - p
    U1, J1 = UJ(t, q)
    U2, J2 = UJ(t * t, q * q)
    inverse = div(ONE, root(q * q - t * t, q * q))
    return add(BETA, scale(J1, -2), scale(U1, -p, q), J2, scale(U2, p * t, q * q),
               scale(add(U2, inverse), p * p, 4 * q * q), iv(10 * p ** 4, 24 * q * q * (10 * q * q - 12 * p * p)))


def B(p, q):
    t = q - p
    need(t > 0, 'B at s=1')
    if p == 0:
        return ZERO
    J1 = UJ(t, q)[1]
    return add(BETA, neg(div(mul(J1, J1), UJ(t * t, q * q)[1])))


def cross_sum(x):
    """upper bound of the series (24) at the rational x <= 1/2"""
    total, central = Fraction(0), Fraction(1)
    for m in range(2, 81):
        central *= Fraction(2 * m - 3, 2 * m - 2)
        term = central * (m - 1) ** 2 * (m * x ** (m - 2) + x ** (2 * m - 4)) / ((2 * m - 1) * 2 * m)
        total += term
    return total + 3 * term


# ---------------------------------------------------------------- coverage
def covered(u, boxes, order):
    """Do the closed boxes cover the part of u where coordinate i >= coordinate k for all (i, k) in order?"""
    if any(u[2 * k] >= u[2 * i + 1] for i, k in order):
        return True
    near = [b for b in boxes if all(max(u[k], b[k]) < min(u[k + 1], b[k + 1]) for k in range(0, len(u), 2))]
    if not near:
        return False
    b = near[0]
    for k in range(0, len(u), 2):
        for z in (b[k], b[k + 1]):
            if u[k] < z < u[k + 1]:
                return (covered(u[:k + 1] + (z,) + u[k + 2:], near, order)
                        and covered(u[:k] + (z,) + u[k + 1:], near, order))
    return True


def check_boxes(domain, boxes, order, name):
    for b in boxes:
        need(len(b) == len(domain) and all(type(z) is int for z in b), name + ': format')
        need(all(domain[k] <= b[k] < b[k + 1] <= domain[k + 1] for k in range(0, len(b), 2)),
             name + ': box outside the range')
    need(covered(tuple(domain), boxes, order), name + ': the boxes do not cover the range')


# ---------------------------------------------------------------- energy part, Lemma 5
def check_energy(leaves):
    need(3 * ENERGY[1] <= GRID and cross_sum(Fraction(1, 3)) < Fraction(24, 100), 'cross terms at 1/3')
    gap = iv(*GAP)[1]
    need(B(ENERGY[1], GRID)[0] > gap, 'cut')
    check_boxes(ENERGY, [tuple(x[:6]) for x in leaves], ((0, 1), (1, 2), (0, 2)), 'energy')
    for x in leaves:
        lower, upper = x[0:6:2], x[1:6:2]
        if 25 * max(upper) <= GRID:
            continue                                    # all s_i <= .04
        low = sum(B(p, GRID)[0] for p in lower)
        if low > gap:
            continue
        i, j = x[6:]
        need(type(i) is int and type(j) is int and 1 <= i <= j and j >= 1000, 'energy: parameters')
        a, b, c = upper
        products = 2 * ((a * b) ** 2 + (a * c) ** 2 + (b * c) ** 2)
        pure = sum(P(p, GRID)[1] for p in upper) + iv(24 * products, 100 * GRID ** 4)[1]
        total = sum(W(p, GRID)[1] for p in upper) + iv(49 * products, 100 * GRID ** 4)[1]
        need(4 * ((j - i) * low - (j - 1000) * gap) * i * j > 10 ** 6 * (pure * (j - i) + total * i),
             'energy: inequality (29) at ' + str(x))
    print('energy threshold: %d boxes' % len(leaves), flush=True)


# ---------------------------------------------------------------- one-variable functions on the mesh
NODE, HALF = range(N + 1), range(2 * N + 1)
NIL = [0] * (N + 1)


def low(f):
    """corrected lower node values of a convex function given by enclosures on the mesh 1/(2N), Lemma 6"""
    d = [max(0, f[2 * i][1] + f[2 * i + 2][1] - 2 * f[2 * i + 1][0]) for i in range(N)] + [0]
    return [f[2 * i][0] - max(d[i], d[i - 1] if i else 0) for i in NODE]


JN = [UJ(i, N)[1] for i in NODE]
JLOW = low([UJ(i, 2 * N)[1] for i in HALF])
MINUS_J = [-x[1] for x in JN]
PU = [scale(UJ(i, N)[0], i, N) for i in NODE]


def rotation_kernel(circle):
    """truncated series of the kernel of the uniform sphere or circle, coefficients rounded down"""
    terms = 4000
    central, moment, coefficient = S, S, [0]
    for m in range(1, terms + 1):
        if m > 1:
            central = central * (2 * m - 3) // (2 * m - 2)
        eta = central // ((2 * m - 1) * 2 * m)
        moment = moment * (2 * m - 1) // (2 * m)
        coefficient.append(eta * moment // S if circle else eta // (2 * m + 1))
    f = []
    for i in HALF:
        r = 0
        for x in reversed(coefficient):
            r = r * i // (2 * N) + x
        f.append((r, r + terms + 2))
    return low(f)


# ---------------------------------------------------------------- planar kernel (35)
SH = 48
UNIT = 1 << SH
CELL = SH - 12
TABLE = [UJ(i, 1 << 12) for i in range((1 << 12) + 1)]
JLO = [x[1][0] >> 22 for x in TABLE]
JHI = [-((-x[1][1]) >> 22) for x in TABLE]
SLOPE = [x[0][0] >> 23 for x in TABLE]                   # J' = U/2


def j_lower(z):
    i = z >> CELL
    return JLO[i] + (SLOPE[i] * (z - (i << CELL)) >> SH)


def j_upper(z):
    if z >= UNIT:
        return JHI[-1]
    i = z >> CELL
    return JHI[i] + ((JHI[i + 1] - JHI[i]) * (z - (i << CELL)) >> CELL) + 1


def planar(q, r):
    """corrected lower node values of h(p_2, p_3) for the squares q/N, r/N, Lemma 6"""
    D = 2 * N * N

    def ends(a, b):
        s = (q * a + r * b) << SH
        t = isqrt(4 * q * r * a * b << 2 * SH)
        return (s + t) // D, max(0, (s - t - 1) // D)

    def lower(a, b):
        x, y = ends(a, b)
        return (j_lower(min(x, UNIT)) + j_lower(y)) >> 1

    def upper(a, b):
        x, y = ends(a, b)
        return ((j_upper(min(x + 2, UNIT)) + j_upper(y + 2)) >> 1) + 1

    lo = [[lower(2 * j, 2 * k) for k in range(N + 1 - j)] for j in NODE]
    hi = [[upper(2 * j, 2 * k) for k in range(N + 1 - j)] for j in NODE]
    first = [[max(0, hi[j][k] + hi[j + 1][k] - 2 * lower(2 * j + 1, 2 * k)) for k in range(N - j)] for j in range(N)]
    second = [[max(0, hi[j][k] + hi[j][k + 1] - 2 * lower(2 * j, 2 * k + 1)) for k in range(N - j)] for j in range(N)]
    loss = [[0] * (N + 1 - j) for j in NODE]
    for j in NODE:
        for k in range(N + 1 - j):
            if j + k < N:
                x = first[j][k] + second[j][k]
                for a, b in ((j, k), (j + 1, k), (j, k + 1)):
                    loss[a][b] = max(loss[a][b], x)
            if j and k:
                x = first[j - 1][k] + second[j][k - 1]
                for a, b in ((j, k), (j - 1, k), (j, k - 1)):
                    loss[a][b] = max(loss[a][b], x)
    return [[(x - y) << 22 for x, y in zip(lo[j], loss[j])] for j in NODE]


PLANAR = {}


def planar_table(q, r):
    if (q, r) not in PLANAR:
        if (r, q) in PLANAR:
            t = PLANAR[r, q]
            PLANAR[q, r] = [[t[k][j] for k in range(N + 1 - j)] for j in NODE]
        else:
            PLANAR[q, r] = planar(q, r)
    return PLANAR[q, r]


def self_energy(atoms):
    """upper bound of <mu, mu> for atoms (q_1, q_2, q_3, mass) in units 1/N and 1/1000, averaged over reflections"""
    total = 0
    for x in atoms:
        for y in atoms:
            r = [isqrt(x[i] * y[i] << 2 * SH) for i in range(3)]
            v = 0
            for a in (1, -1):
                for b in (1, -1):
                    z = abs(r[0] + a * r[1] + b * r[2]) + 3
                    v += j_upper(min(UNIT, (z * z // (N * N) >> SH) + 1))
            total += x[3] * y[3] * (-(-v // 4))
    return -(-(total << 22) // 10 ** 6)


# ---------------------------------------------------------------- the rows
# A row is (f_1, f_2, f_3, f_23, f_123, cc, cb, rhs, atoms) and means
#   int [sum f + sum of weight * h over atoms] + (cc + b cb) c <= rhs.
# The f are lower node values, cc, cb, rhs are enclosures.
# 0..38: 13 rows per line: (30), (32), (31) and ten rows (36)
# 39..138: rows (37); 139: (38); 140..142: signs; 143: F_2 >= F_3; 146..: measures (33)
SIGN_Q = [(sign, q) for sign in (1, -1) for q in (3, 6, 12, 25, 50)]
SPLIT = [(a, h) for a in (20, 30, 45, 70, 100) for h in (20, 30, 45, 70, 100, 130, 200) if a <= h]
LINES = ((1,), (2,), (1, 2), (0, 1, 2))
MEASURE = 146


def multiple_of_J(k):
    """lower node values of (k/100) J"""
    return [k * x // 100 for x in JLOW] if k >= 0 else [(k * x[1]) // 100 for x in JN]


def shift(k, c0):
    """k c^2 >= k (2 c0 c - c0^2): the coefficient of c and the constant, k in units 1/100, c0 in units 1/(2C)"""
    return iv(k * c0, 100 * C), iv(k * c0 * c0, 100 * 4 * C * C)


def norm_bound(box):
    return add(*[B(N - x[1], N) for x in box])


def row(i, box, c0, signs):
    f = [NIL] * 5
    if i < 39:
        j, kind = divmod(i, 13)
        x, X = box[j]
        z = N - x
        D = 2 * N * N
        if kind == 0:
            f[j] = low([add(scale(UJ(x * a, D)[0], z * a, D), mul(K0, UJ(x * a, D)[1])) for a in HALF])
            U, J = UJ(X, N)
            return (*f, K0, ZERO, add(scale(U, N - X, N), mul(K0, J), scale(L0, N - X, N)), ())
        if kind < 3:
            f[4] = [-((2 * z * a * S + 3 * N * N - 1) // (3 * N * N)) for a in NODE]
            if kind == 1:
                f[j] = MINUS_J
                return (*f, neg(ONE), ZERO, add(neg(BETA), scale(ALPHA, z, 2 * N)), ())
            f[j] = [-UJ(X * a, N * N)[1][1] for a in NODE]
            return (*f, neg(ONE), ZERO, neg(UJ(x, N)[1]), ())
        need(4 * x >= N, 'row (36) outside its range')
        sign, q = SIGN_Q[kind - 3]
        slope, constant = shift(q, c0)
        f = [multiple_of_J(q - (100 * sign if l == j else 0)) for l in range(3)] + [NIL, NIL]
        k = 3 * q - 100 * sign
        return (*f, add(iv(k, 100), slope), iv(q, 100), add(scale(W(z, N), 25, q), scale(BETA, k, 100), constant), ())
    if i < 139:
        n, m = divmod(i - 39, len(SPLIT))
        lines, (a, h) = LINES[n], SPLIT[m]
        s = [N - box[j][0] for j in lines]
        o = sorted(s)
        need(100 * o[-1] <= 55 * N and (len(o) == 1 or (100 * o[-1] <= 45 * N and 100 * o[-2] <= 33 * N)
                                        or (100 * o[-1] <= 50 * N and 100 * o[-2] <= 20 * N)),
             'row (37) outside its range')
        x = 2 * sum((s[p] * s[q]) ** 2 for p in range(len(s)) for q in range(p))
        pure = add(*[P(y, N) for y in s], iv(34 * x, 100 * N ** 4))
        total = add(*[W(y, N) for y in s], iv(59 * x, 100 * N ** 4))
        slope, constant = shift(h, c0)
        k = 3 * h - 100 * len(lines)
        f = [multiple_of_J(h - (100 if j in lines else 0)) for j in range(3)] + [NIL, NIL]
        return (*f, add(iv(k, 100), slope), iv(h, 100),
                add(constant, scale(BETA, k, 100), scale(norm_bound(box), a - h, 100), scale(pure, 25, a),
                    scale(add(total, neg(pure)), 25, h)), ())
    if i == 139:
        e = max(iv(*GAP)[0], norm_bound(box)[0])
        return (JLOW, JLOW, JLOW, NIL, NIL, iv(3), ONE, add(scale(BETA, 3), (-e, -e)), ())
    if i == 143:
        f[1] = [BETA[0] * a // N for a in NODE]
        f[2] = [(-BETA[1] * a) // N for a in NODE]
        return (*f, ZERO, ZERO, ZERO, ())
    need(140 <= i <= 142, 'unknown row')
    j = i - 140
    f[j] = [(BETA[0] * a if signs[j] else -BETA[1] * a) // N for a in NODE]
    return (*f, ZERO, ZERO, BETA if signs[j] else neg(BETA), ())


def planar_row(atoms, c0):
    f1, se = atoms['f1'], atoms['self']
    slope, constant = shift(100, c0)
    return (f1, MINUS_J, MINUS_J, NIL, NIL, add(iv(3), slope), ONE, (0, se + constant[1]), atoms['planar'])


def prepare_planar(atoms):
    need(all(len(a) == 4 and all(type(z) is int and z >= 0 for z in a) and sum(a[:3]) <= N for a in atoms),
         'measure outside the ball')
    f1 = MINUS_J
    for a in atoms:
        if a[0]:
            g = low([UJ(a[0] * t, 2 * N * N)[1] for t in HALF])
            f1 = [x + 2 * a[3] * y // 1000 for x, y in zip(f1, g)]
    return {'f1': f1, 'planar': tuple((a[1], a[2], 2 * a[3]) for a in atoms if a[1] + a[2]), 'self': self_energy(atoms)}


def rotational_row(measure, sphere, circle):
    """m times the uniform sphere, q times the uniform circle in v_1 = 0, pole pairs of masses w, all in units 1/20"""
    m, q, w = measure
    need(len(w) == 3 and all(type(z) is int and z >= 0 for z in (m, q, *w)), 'measure not positive')
    K1 = add(scale(ALPHA, 3, 4), neg(ONE))              # 3 pi/8 - 1
    K2 = add(div(iv(2), ALPHA), neg(ONE))               # 4/pi - 1
    f = [[2 * w[i] * JLOW[p] // 20 - JN[p][1] for p in NODE] for i in range(3)]
    f += [[2 * q * x // 20 for x in circle], [2 * m * x // 20 for x in sphere]]
    rhs = add(scale(K1, m * m + 2 * m * q + 2 * m * sum(w), 400), scale(K2, q * q + 2 * q * (w[1] + w[2]), 400),
              scale(BETA, sum(x * x for x in w), 400))
    return (*f, iv(3), ONE, rhs, ())


# ---------------------------------------------------------------- one box and one sign case
def certify(u, signs, multipliers, mass_price, get_row):
    """Phi_1 > 0 on the box u in the given sign case, by (39) and (40)"""
    s1, s2, s3 = signs
    tb = div(scale(BETA, 4), ALPHA)
    G = [[M * (scale(BETA, 2 * s1 * a, N)[0] - mul(tb, PU[a])[1]) for a in NODE]]
    G += [[-M * mul(scale(BETA, a, N), add(LAMBDA, iv(-s)))[1] for a in NODE] for s in (s2, s3)]
    G += [NIL, NIL]
    cc, cb, rhs, weights = [-2 * M * LAMBDA[1], -2 * M * LAMBDA[0]], [0, 0], 0, {}
    for i, v in multipliers.items():
        need(type(v) is int and v >= 0, 'negative multiplier')
        r = get_row(i)
        G = [g if f is NIL else [a + v * b for a, b in zip(g, f)] for g, f in zip(G, r)]
        for e in (0, 1):
            cc[e] += v * r[5][e]
            cb[e] += v * r[6][e]
        rhs += v * r[7][1]
        for q, p, m in r[8]:
            weights[q, p] = weights.get((q, p), 0) + v * m
    # minimum over the nodes, first over p_2 at fixed p_2 + p_3
    n1, n2, n3 = u[3], u[5], u[7]
    tables = [(w, planar_table(*key)) for key, w in weights.items()]
    best = [None] * (N + 1)
    for j in range(n2 + 1):
        K = min(n3, N - j) + 1
        plane = [0] * K
        for w, t in tables:
            plane = [x + w * z for x, z in zip(plane, t[j])]
        for k in range(K):
            x = plane[k] // 1000 + G[1][j] + G[2][k]
            if best[j + k] is None or x < best[j + k]:
                best[j + k] = x
    for s in NODE:
        if best[s] is not None:
            outer = best[s] + G[3][s]
            if any(outer + G[4][a + s] + G[0][a] < mass_price * S for a in range(min(n1, N - s) + 1)):
                return False
    # the remainder is affine in b and in c
    k = add(scale(BETA, 4), mul(BETA, add(scale(LAMBDA, 2), iv(-(2 * s1 + s2 + s3)))))
    for b in u[:2]:
        slope = (cc[0] + mass_price * S + b * cb[0] // N, cc[1] + mass_price * S - (-b * cb[1] // N))
        value = M * k[0] - rhs + 3 * mass_price * S + b * mass_price * S // N
        if min(value + x * c // C for x in slope for c in u[8:10]) <= 0:
            return False
    return True


def check_part(name, domain, cases, leaves, planar_measures, rotational):
    away = name.startswith('away')
    # In the parts near the pole the lines 2, 3 are labelled so that tau_2 >= tau_3, away from it so that F_2 >= F_3.
    check_boxes(domain, [tuple(u) for u, _ in leaves], () if away else ((2, 3),), name)
    for u, certificates in leaves:
        need(sorted(certificates) == sorted(str(q) for q in cases), name + ': sign cases')
        box = [u[2:4], u[4:6], u[6:8]]
        c0 = 0 if away else u[8] + u[9] if u[8] > -310 else 2 * u[9]
        cache = {}

        def get_row(i, signs):
            if away:
                need(i in (0, 1, 2, 13, 14, 15, 142, 143) or i >= MEASURE + len(planar_measures), 'row not allowed')
            else:
                need(0 <= i < 143 or MEASURE <= i < MEASURE + len(planar_measures), 'row not allowed')
            if i >= MEASURE + len(planar_measures):
                need(i < MEASURE + len(planar_measures) + len(rotational), 'unknown row')
                return rotational[i - MEASURE - len(planar_measures)]
            key = (i, signs) if 140 <= i <= 142 else i
            if key not in cache:
                if i >= MEASURE:
                    if isinstance(planar_measures[i - MEASURE], list):
                        planar_measures[i - MEASURE] = prepare_planar(planar_measures[i - MEASURE])
                    cache[key] = planar_row(planar_measures[i - MEASURE], c0)
                else:
                    cache[key] = row(i, box, c0, signs)
            return cache[key]

        for q in cases:
            y, mass_price = certificates[str(q)]
            need(type(mass_price) is int, 'format')
            signs = (q >> 2 & 1, q >> 1 & 1, q & 1)
            need(certify(u, signs, {int(i): v for i, v in y.items()}, mass_price, lambda i: get_row(i, signs)),
                 '%s: box %s, sign case %s' % (name, u, signs))
    b, t = domain[:2], domain[2:4]
    print('%s: b in [%g, %g], tau_1 in [%g, %g], %d boxes, %d sign cases each'
          % (name, b[0] / N, b[1] / N, t[0] / N, t[1] / N, len(leaves), len(cases)), flush=True)


def check(certificate):
    need(mul(BETA, BETA)[1] * 500 < 163 * S, 'beta^2/2 < .163')
    need(100 * LAMBDA[0] > 228 * S, '4 beta > 2.28')
    need(cross_sum(Fraction(1, 2)) < Fraction(34, 100), 'cross terms at 1/2')
    check_energy(certificate['energy'])
    sphere, circle = rotation_kernel(False), rotation_kernel(True)
    rotational = [rotational_row(m, sphere, circle) for m in certificate['rotational']]
    planar_measures = list(certificate['planar'])
    for name, domain, cases in PARTS:
        check_part(name, domain, cases, certificate[name], planar_measures, rotational)
    print('PASS', flush=True)


if __name__ == '__main__':
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_fourth_weight.json')) as file:
        check(json.load(file))
