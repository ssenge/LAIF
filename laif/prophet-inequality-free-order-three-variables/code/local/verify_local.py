"""Verification of Lemma 8 of proof.md (Section 7.4), used for Theorem 6.

usage:  python3 -I verify_local.py [slab ...]      slabs 0, 1, 2, 3; default: all four

Slab k is a range of e:  [0, 1/20], [1/20, 3/50], [3/50, 7/100], [7/100, 2/25].
The parameter box (q1, q2, q3, u) in [0,1]^4 is bisected, starting from the whole box.
A box is closed only by one of these four tests, all in exact rational arithmetic:
  order  it contains no point with q1 <= q2 <= q3;
  tail   test (T) of proof.md;
  far    test (P) of proof.md, by listing the vertices of a polytope in three variables;
  dual   test (D) of proof.md, by explicit multipliers.
Every other box is split. If all boxes are closed, the lemma holds for the slab.

Floating-point numbers are used only to propose multipliers (scipy's linear programming)
and to guess which test to try. The proposals are rounded to rational numbers and then
checked exactly, so an error of the solver can only lead to more boxes, never to a wrong
result. A proposal that fails the exact test is counted as "rejected" and the box is split.
Box corners are dyadic numbers with few digits, so they are exact as floats.
Needs numpy and scipy. The exact part uses Python integers and fractions.
"""
import itertools
import math
import sys
import time
from fractions import Fraction as Fr

import numpy as np
import scipy
from scipy.optimize import linprog

SLABS = [(Fr(0), Fr(1, 20)), (Fr(1, 20), Fr(3, 50)), (Fr(3, 50), Fr(7, 100)), (Fr(7, 100), Fr(2, 25))]
HALF, ZERO, ONE = Fr(1, 2), Fr(0), Fr(1)
ORD = list(itertools.permutations(range(3)))
FULL = (0, 1, 2)

# rows (11): for an order and a set T, the sets of members of T before each j, the
# indicator of T, and T itself; equal rows are listed once
ROWS = []
for _o in ORD:
    for _t in itertools.product((0, 1), repeat=3):
        _pre, _c = [None] * 3, ()
        for _j in _o:
            _pre[_j] = tuple(sorted(_c))
            if _t[_j]:
                _c += (_j,)
        _row = (tuple(_pre), _t, tuple(sorted(_c)))
        if _row not in ROWS:
            ROWS.append(_row)
NY = len(ROWS)
BEFORE = [[tuple(sorted(o[:o.index(j)])) for j in range(3)] for o in ORD]


def prod(q, s):
    x = ONE
    for i in s:
        x *= q[i]
    return x


# ---------------------------------------------------------------- exact tests

def tail_exact(lo, hi, e2):
    """(T): -(u-1/2)^2 + e u(2-u) <= 0 on the box."""
    if hi[3] <= HALF:
        dist = HALF - hi[3]
    elif lo[3] >= HALF:
        dist = lo[3] - HALF
    else:
        return False
    return e2 * hi[3] * (2 - hi[3]) <= dist * dist


def dual_exact(lo, hi, e1, e2, mult, sign):
    """(D) for given multipliers. For e1 = 0, sign = 1 is the part Q <= 1-u of the box
    and sign = -1 the part Q >= 1-u."""
    y, lam, nu, rho = mult
    if lo[3] <= 0 or rho < 0 or min(lam) < 0 or sum(lam) != 1 or any(v < 0 for v, _ in y):
        return False
    if e1 == 0:
        if rho != 0 or any(n * sign < 0 for n in nu):
            return False
        u0 = min(max(HALF, lo[3]), hi[3])
    else:
        u0 = (lo[3] + hi[3]) / 2
    snu = sum(nu)
    for r in (1 - lo[3], 1 - hi[3]):
        L = [r * a + b for a, b in zip(lam, nu)]
        if min(L) < 0:
            return False
        for l in range(3):
            if e2 / lo[3] > rho + sum(L[k] for k in range(6) if ORD[k][2] == l):
                return False
    for q0, q1, q2, u in itertools.product(*zip(lo, hi)):
        q, r = (q0, q1, q2), 1 - u
        Q = q0 * q1 * q2
        L = [r * a + b for a, b in zip(lam, nu)]
        for j in range(3):
            a = sum(l * prod(q, b[j]) for l, b in zip(L, BEFORE))
            z = [(v * prod(q, row[0][j]), row[1][j]) for v, row in y]
            if a + sum(x for x, _ in z) < 1:                               # sigma_j
                return False
            if a + sum(x for x, t in z if t) > prod(q, [k for k in FULL if k != j]):   # D_j
                return False
        yq = sum(v * prod(q, row[2]) for v, row in y)
        b = -2 * (u0 - HALF) * (u - HALF) + (u0 - HALF) ** 2 + snu * (Q - r) + rho * u * Q
        for e in ((e2,) if e1 == 0 else (e1, e2)):
            if b + e * (yq - Q) > 0:
                return False
    return True


TRI = np.array(list(itertools.combinations(range(15), 3)))


def det(M):
    return (M[:, 0, 0] * (M[:, 1, 1] * M[:, 2, 2] - M[:, 1, 2] * M[:, 2, 1])
            - M[:, 0, 1] * (M[:, 1, 0] * M[:, 2, 2] - M[:, 1, 2] * M[:, 2, 0])
            + M[:, 0, 2] * (M[:, 1, 0] * M[:, 2, 1] - M[:, 1, 1] * M[:, 2, 0]))


def sqrt_below(x):
    return Fr(math.isqrt(int(x * 2 ** 60)), 2 ** 30)


def far_exact(lo, hi, e2, parts=6):
    """(P): r(1-R)+S <= 1/4 on the box, with [0, e2] for S cut into equal parts."""
    ql, qh = lo[:3], hi[:3]
    r1, r2 = 1 - hi[3], 1 - lo[3]
    if r1 <= 0:
        return False
    Qh, sq = prod(qh, FULL), sqrt_below(prod(ql, FULL))

    def low(x):                                   # lower bound of 1 - x/r on [r1, r2]
        return 1 - x / (r1 if x > 0 else r2)
    unit = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
    for k in range(parts):
        s0, s1 = e2 * k / parts, e2 * (k + 1) / parts
        C, h = [list(v) for v in unit], [ZERO] * 3
        for o, b in zip(ORD, BEFORE):
            C.append([prod(qh, b[j]) for j in range(3)])
            h.append(low(Qh - s0 * prod(ql, o[:2])))
        for o in (FULL, (0, 2, 1), (1, 0, 2)):
            a, b = C[3 + ORD.index(o)], C[3 + ORD.index(o[::-1])]
            C.append([(x + y) / 2 for x, y in zip(a, b)])
            h.append(low(Qh - s0 * sq))
        for i in range(3):
            C.append([-x for x in unit[i]])
            h.append(ql[i] - 1)
        den = 1
        for v in [x for c in C for x in c] + h:
            den = den * v.denominator // math.gcd(den, v.denominator)
        CC = np.array([[int(x * den) for x in c] for c in C], dtype=object)
        hh = np.array([int(x * den) for x in h], dtype=object)
        M, g = CC[TRI], hh[TRI]
        d = det(M)
        ok = d != 0
        M, g, d = M[ok], g[ok], d[ok]
        num = []
        for i in range(3):
            N = M.copy()
            N[:, :, i] = g
            num.append(det(N))
        sg = np.where(d > 0, 1, -1)
        num = np.array([n * sg for n in num], dtype=object).T
        d = d * sg
        f = np.ones(len(d), bool)
        for a in range(15):
            f &= (num.dot(CC[a]) >= hh[a] * d).astype(bool)
        verts = [prod([ql[i] + Fr(n[i], m) for i in range(3)], FULL) for n, m in zip(num[f], d[f])]
        if not verts:
            continue                              # empty polytope: no law belongs to this part
        R = max(min(verts), r1 / (1 - s0))
        if max(r1 * (1 - R), r2 * (1 - R)) + s1 > Fr(1, 4):
            return False
    return True


# ------------------------------------------- proposals in floating-point numbers

SUB = [s for k in range(4) for s in itertools.combinations(range(3), k)]
IX = {s: i for i, s in enumerate(SUB)}
ZP = np.array([[IX[p] for p in row[0]] for row in ROWS])
ZT = np.array([row[1] for row in ROWS])
ZC = np.array([IX[row[2]] for row in ROWS])
OP = np.array([[IX[p] for p in b] for b in BEFORE])
OTH = [IX[tuple(k for k in range(3) if k != j)] for j in range(3)]
NV = NY + 20                                      # y, lambda, nu+, nu-, rho, value
GAP = 1e-6


def rat(x):
    return Fr(max(0, round(x * 2 ** 36)), 2 ** 36)


def propose(lo, hi, e1, e2, sign):
    A, b = [], []
    u0 = min(max(.5, lo[3]), hi[3]) if e1 == 0 else (lo[3] + hi[3]) / 2
    for q0, q1, q2, u in itertools.product(*zip(lo, hi)):
        q, r = (q0, q1, q2), 1 - u
        M = np.array([np.prod([q[i] for i in s]) for s in SUB])
        Q, OQ, YP = M[-1], M[OP], M[ZP]
        for j in range(3):
            a = np.zeros(NV)
            a[:NY], a[NY:NY + 6] = -YP[:, j], -r * OQ[:, j]
            a[NY + 6:NY + 12], a[NY + 12:NY + 18] = -OQ[:, j], OQ[:, j]
            A.append(a), b.append(-1 - GAP)
            a = np.zeros(NV)
            a[:NY], a[NY:NY + 6] = YP[:, j] * ZT[:, j], r * OQ[:, j]
            a[NY + 6:NY + 12], a[NY + 12:NY + 18] = OQ[:, j], -OQ[:, j]
            A.append(a), b.append(M[OTH[j]] - GAP)
        tan = -2 * (u0 - .5) * (u - .5) + (u0 - .5) ** 2
        for e in ({e2} if e1 == 0 else {e1, e2}):
            a = np.zeros(NV)
            a[:NY], a[NY + 6:NY + 12], a[NY + 12:NY + 18] = M[ZC], (Q - r) / e, -(Q - r) / e
            a[-2], a[-1] = u * Q / e, -1
            A.append(a), b.append(Q - tan / e)
    for r in {1 - lo[3], 1 - hi[3]}:
        for l in range(3):
            a = np.zeros(NV)
            for o in range(6):
                if ORD[o][2] == l:
                    a[NY + o], a[NY + 6 + o], a[NY + 12 + o] = -r, -1, 1
            a[-2] = -1
            A.append(a), b.append(-e2 / lo[3] - GAP)
        for o in range(6):
            a = np.zeros(NV)
            a[NY + o], a[NY + 6 + o], a[NY + 12 + o] = -r, -1, 1
            A.append(a), b.append(-GAP)
    E = np.zeros((1, NV))
    E[0, NY:NY + 6] = 1
    bd = [(0, None)] * (NV - 1) + [(None, None)]
    if e1 == 0:
        bd[NV - 2] = (0, 0)
        if sign > 0:
            bd[NY + 12:NY + 18] = [(0, 0)] * 6
        else:
            bd[NY + 6:NY + 12] = [(0, 0)] * 6
    c = np.zeros(NV)
    c[-1] = 1
    s = linprog(c, A_ub=np.array(A), b_ub=np.array(b), A_eq=E, b_eq=[1], bounds=bd, method='highs')
    if s.status != 0 or s.fun >= -1e-6:
        return None
    x = s.x
    y = [(rat(v), row) for v, row in zip(x[:NY], ROWS)]
    lam = [rat(v) for v in x[NY:NY + 6]]
    k = lam.index(max(lam))
    lam[k] += 1 - sum(lam)
    nu = [rat(v) - rat(w) for v, w in zip(x[NY + 6:NY + 12], x[NY + 12:NY + 18])]
    return [(v, row) for v, row in y if v > 0], lam, nu, rat(x[-2])


def far_guess(lo, hi, e2, parts=6):
    ql, qh = np.array(lo[:3]), np.array(hi[:3])
    r1, r2 = 1 - hi[3], 1 - lo[3]
    Qh, Ql = qh.prod(), ql.prod()
    for k in range(parts):
        s0, s1 = e2 * k / parts, e2 * (k + 1) / parts
        C, h = [np.eye(3)[i] for i in range(3)], [0.] * 3
        for o, b in zip(ORD, BEFORE):
            C.append([np.prod(qh[list(p)]) for p in b])
            x = Qh - s0 * Ql / max(qh[o[2]], 1e-9)
            h.append(1 - x / (r1 if x > 0 else r2))
        for o in (FULL, (0, 2, 1), (1, 0, 2)):
            a, b = C[3 + ORD.index(o)], C[3 + ORD.index(o[::-1])]
            C.append((np.array(a) + np.array(b)) / 2)
            x = Qh - s0 * Ql ** .5
            h.append(1 - x / (r1 if x > 0 else r2))
        for i in range(3):
            C.append(-np.eye(3)[i])
            h.append(-(1 - ql[i]))
        C, h = np.array(C, float), np.array(h)
        M = C[TRI]
        g = abs(np.linalg.det(M)) > 1e-9
        R = 0.
        if g.any():
            B = np.linalg.solve(M[g], h[TRI][g][..., None])[..., 0]
            ok = (B @ C.T >= h - 1e-8).all(1)
            if ok.any():
                R = np.prod(ql + B[ok], axis=1).min()
        R = max(R, r1 / (1 - s0))
        if max(r1 * (1 - R), r2 * (1 - R)) + s1 - .25 >= -1e-7:
            return False
    return True


# ------------------------------------------------------------------ subdivision

def close(a, b, lo, hi, e1, e2, stat):
    """name of the exact test that closes the box, or None"""
    if lo[0] > hi[1] or lo[1] > hi[2]:
        return 'order'
    if tail_exact(lo, hi, e2):
        return 'tail'
    if max(y - x for x, y in zip(a, b)) > .26:
        return None
    f1, f2 = float(e1), float(e2)
    if b[3] < 1 and b[0] * b[1] * b[2] < 1 - a[3] and far_guess(a, b, f2):
        if far_exact(lo, hi, e2):
            return 'far'
        stat['rejected'] += 1
    if e1 > 0:
        signs = [0]
    else:
        signs = [1] if prod(lo, FULL) <= 1 - lo[3] else []      # part Q <= 1-u is not empty
        signs += [-1] if prod(hi, FULL) >= 1 - hi[3] else []    # part Q >= 1-u is not empty
    for s in signs:
        m = propose(a, b, f1, f2, s)
        if m is None:
            return None
        if not dual_exact(lo, hi, e1, e2, m, s):
            stat['rejected'] += 1
            return None
    return 'dual'


def run(k):
    e1, e2 = SLABS[k]
    t0 = time.time()
    stat = dict(order=0, tail=0, far=0, dual=0, rejected=0)
    vol = ZERO
    stack = [((0.,) * 4, (1.,) * 4)]
    while stack:
        a, b = stack.pop()
        lo, hi = [Fr(x) for x in a], [Fr(x) for x in b]
        t = close(a, b, lo, hi, e1, e2, stat)
        if t:
            stat[t] += 1
            v = ONE
            for x, y in zip(lo, hi):
                v *= y - x
            vol += v
            continue
        w = [y - x for x, y in zip(a, b)]
        i = w.index(max(w))
        if w[i] < 1e-6:
            sys.exit(f'slab {k}: NOT VERIFIED, box {a} {b} is still open')
        m = (a[i] + b[i]) / 2
        stack.append((a, b[:i] + (m,) + b[i + 1:]))
        stack.append((a[:i] + (m,) + a[i + 1:], b))
    if vol != 1:
        sys.exit(f'slab {k}: NOT VERIFIED, volume {vol}')
    n = stat['far'] + stat['dual']
    print(f'slab {k}: e in [{e1}, {e2}] VERIFIED; closed boxes: order {stat["order"]}, tail {stat["tail"]}, '
          f'far {stat["far"]}, dual {stat["dual"]} (far + dual = {n}); rejected proposals {stat["rejected"]}; '
          f'total volume {vol}; {time.time() - t0:.0f} s', flush=True)
    return n


if __name__ == '__main__':
    ks = [int(x) for x in sys.argv[1:]] or [0, 1, 2, 3]
    print(f'Python {sys.version.split()[0]}, numpy {np.__version__}, scipy {scipy.__version__}', flush=True)
    total = sum(run(k) for k in ks)
    if sorted(set(ks)) == [0, 1, 2, 3]:
        print(f'ALL FOUR SLABS VERIFIED: e in [0, 2/25], {total} far and dual boxes')
