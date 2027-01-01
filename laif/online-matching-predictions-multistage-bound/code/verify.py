"""Checks for the upper bounds on consistency in k-stage matching with predictions.

U is the bound of Theorem A (two supply types), V the bound of Theorem B (three supply types).
Parts 1 to 6 use the standard library only; the parts marked exact use rational arithmetic.
Parts 7 and 8 solve linear programs and are skipped if scipy is missing.
Usage: python verify.py          (a few seconds)
       python verify.py --long   (adds the linear program of [R3] at n = 200, a few minutes)
"""
import math
import sys
from fractions import Fraction as F
from itertools import combinations

INF = None  # stands for k = infinity (online)


def C2(R):
    return 2 * math.sqrt(1 - R) - (1 - R)


def Ck(R, k):
    """Achievable consistency of [R1]."""
    return 1 + R + math.log(1 - R) if k is INF else k * (1 - R) ** (1 / k) + R - (k - 1)


def Rk(k):
    return 1 - math.exp(-1) if k is INF else 1 - (1 - 1 / k) ** k


def ell(y, m):
    return (math.exp(-y) if m is INF else (1 - y / m) ** m) - 1 + y


def dell(y, m):
    return 1 - (math.exp(-y) if m is INF else (1 - y / m) ** (m - 1))


def argmax(f, R, grid=2000):
    """Maximizer of f on (0, R): grid search, then ternary search around the best grid point."""
    i = max(range(1, grid), key=lambda j: f(R * j / grid))
    lo, hi = R * (i - 1) / grid, R * (i + 1) / grid
    for _ in range(80):
        p, q = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(p) < f(q):
            lo = p
        else:
            hi = q
    return (lo + hi) / 2


def U(R, k, grid=2000):
    """Theorem A: 1 - max_y y(R-y)/(1-y-l_{k-1}(y)); returns (bound, y, alpha)."""
    m = INF if k is INF else k - 1

    def h(y):
        return y * (R - y) / (1 - y - ell(y, m))

    y = argmax(h, R, grid)
    return 1 - h(y), y, (R - y) / (1 - y - ell(y, m))


def weight_a(y, R, m):
    return (R - y) / (1 - R - ell(y, m))


def gain(y, s, R, m):
    """The function F(y, s) of Theorem B."""
    a = weight_a(y, R, m)
    return (a * y + s * (a * (y - ell(y, m)) - (1 - R) * s)) / (1 + a + s)


def best_s(y, R, m):
    """Maximizer of F(y, .) on [0, infinity)."""
    a, lo = weight_a(y, R, m), ell(y, m)
    e = a * (a * y - (1 + a) * lo)
    return 0.0 if e <= 0 else -(1 + a) + math.sqrt((1 + a) ** 2 + e / (1 - R))


def V(R, k, grid=2000):
    """Theorem B: 1 - max_{y, s} F(y, s); returns (bound, y, a, s)."""
    m = INF if k is INF else k - 1
    y = argmax(lambda t: gain(t, best_s(t, R, m), R, m), R, grid)
    s = best_s(y, R, m)
    return 1 - gain(y, s, R, m), y, weight_a(y, R, m), s


def loss(y, drops):
    """Lambda_d(y) = sum_s pi_{s-1} d_s (y - d_2 - ... - d_s)."""
    total, share, used = 0, 1, 0
    for d in drops:
        used += d
        total += share * d * (y - used)
        share *= 1 - d
    return total


def name(k):
    return "online" if k is INF else "k=%d" % k


def part1():
    print("1. C_k(R) achievable [R1] | V_k(R), Theorem B | U_k(R), Theorem A | C_2(R)")
    for k in (3, 4, 5, 10, INF):
        for R in (0.4, 0.5, 0.55, 0.575, 0.6, 0.62, 0.625, Rk(k)):
            v, y, a, s = V(R, k)
            print("   %-6s R=%.4f  %.5f | %.5f | %.5f | %.5f   y=%.4f a=%.4f s=%.4f"
                  % (name(k), R, Ck(R, k), v, U(R, k)[0], C2(R), y, a, s))


def part2():
    print("2. Theorem A, grid checks (400 values of R in (0, R_k])")
    for k in (2, 3, 4, 5, 6, 10, 20, 50, 1000, INF):
        m = INF if k is INF else k - 1
        minD = min(1 - y - ell(y, m) for y in (Rk(k) * i / 1000 for i in range(1001)))
        slope, gap, low = 0, 9, 9
        for i in range(1, 401):
            R = Rk(k) * i / 400
            u, y, a = U(R, k, 400)
            slope = max(slope, a * (1 + dell(y, m)))
            low = min(low, u - Ck(R, k))
            if R >= 0.05:
                gap = min(gap, C2(R) - u)
        assert minD > 0 and slope < 1 and low > -1e-9
        assert abs(gap) < 1e-9 or (k != 2 and gap > 0)
        print("   %-6s min D=%.4f  max alpha(1+l')=%.4f  min(C_2-U_k), R>=0.05: %.2e  min(U_k-C_k)=%.1e"
              % (name(k), minD, slope, gap, low))


def part2b():
    assert abs(U(Rk(2), 2)[0] - Rk(2)) < 1e-9
    low = min(V(Rk(k), k)[0] - Rk(k) for k in range(3, 60))
    assert low > 0
    print("   U_2(R_2) = R_2; min over k=3..59 of V_k(R_k) - R_k = %.4f" % low)


def part3():
    print("3. Theorem B against Theorem A, grid checks (100 values of R in (0, R_k])")
    for k in list(range(3, 13)) + [INF]:
        m = INF if k is INF else k - 1
        sign, diff, slope, cap, low, form = 9, 9, 0, 0, 9, 0
        for i in range(1, 101):
            R = Rk(k) * i / 100
            u, y, al = U(R, k, 400)
            sign = min(sign, (al * y - ell(y, m)) / y ** 2)   # > 0 means: s > 0 helps
            v, y1, a, s = V(R, k, 400)
            low = min(low, v - Ck(R, k))
            form = max(form, abs(a * (y1 - ell(y1, m)) - 2 * (1 - R) * s - (1 - v)))
            if R >= 0.1:
                diff = min(diff, u - v)
            for j in range(1, 200):
                t = R * j / 200
                a = weight_a(t, R, m)
                assert a > 0
                slope = max(slope, a * dell(t, m))
                cap = max(cap, best_s(t, R, m) * (1 - a) / a)
        assert sign > 0 and diff > 0 and slope < 1 and cap < 1 and low > -1e-9 and form < 1e-9
        print("   %-6s min (alpha y - l)/y^2 at y*: %.3f  min(U_k-V_k), R>=0.1: %.1e  max a l': %.3f"
              "  max s(1-a)/a: %.3f  min(V_k-C_k): %.1e" % (name(k), sign, diff, slope, cap, low))


def part4():
    print("4. Drop schedule, exact arithmetic")
    for m in range(1, 9):
        for i in range(1, 21):
            y0 = F(i, 20)
            d = [y0 / m] * (m - 1)
            l0, l1 = (1 - y0 / m) ** m - 1 + y0, 1 - (1 - y0 / m) ** (m - 1)
            assert loss(y0, d) == l0
            for y in (F(0), F(1, 3), F(1)):
                assert loss(y, d) == l0 + l1 * (y - y0)
        assert loss(F(1), [F(1, m)] * (m - 1)) == (1 - F(1, m)) ** m
    print("   loss at y0 = l_m(y0), loss at y = tangent at y0, for m=1..8: exact")
    worst = 0
    for m in range(2, 7):
        for y in (0.2, 0.5, 0.9, 1.0):
            best = max(d * (y - d) + (1 - d) * ell(y - d, m - 1)
                       for d in (y * j / 20000 for j in range(20001)))
            worst = max(worst, abs(best - ell(y, m)))
    assert worst < 1e-8
    print("   recursion l_m(y) = max_d d(y-d)+(1-d)l_{m-1}(y-d): max deviation %.1e" % worst)


def certificate(k, R, y0):
    """Exact finite certificate for Theorem A (weights a and 1-a); returns (a, d, n, bound)."""
    m = k - 1
    l0, l1 = (1 - y0 / m) ** m - 1 + y0, 1 - (1 - y0 / m) ** (m - 1)
    a, d = (R - y0) / (1 - y0 - l0), y0 / m
    b, drops = 1 - a, [d] * (m - 1)
    assert 0 < a < 1 and 0 < y0 < R
    assert b * y0 + a * (1 - loss(y0, drops)) == R
    assert b - a * l1 > 0
    n = d.denominator ** (m - 1)
    size = F(n)
    for d_s in drops:
        assert (d_s * size).denominator == 1
        size -= d_s * size
    assert size.denominator == 1
    return a, d, n, 1 - a * y0


def lemma7(k, R, y0, a, s):
    """Exact bound of Lemma 7; returns (Y0, U0, n, bound)."""
    m = k - 1
    l0, l1 = (1 - y0 / m) ** m - 1 + y0, 1 - (1 - y0 / m) ** (m - 1)
    assert a > 0 and s >= 0 and s * (1 - a) <= a and a * l1 < 1 and 0 < y0 < 1
    drops = [y0 / m] * (m - 1)
    Y = (R * (1 + a) - a * (1 - l0 + y0 * l1)) / (1 - a * l1)
    assert Y + a * (1 - loss(Y, drops)) == R * (1 + a)       # threat 1, with equality
    W = R * (1 + a + s) - a - s - (1 - a) * Y
    assert a * (1 - Y) + Y + W + s == R * (1 + a + s)        # threat 2, with equality
    return Y, W, drops[0].denominator ** (m - 1), 1 - (a * Y + s * W) / (1 + a + s)


def part5():
    print("5. Exact certificates (rational arithmetic)")
    R = F(3, 5)
    a, d, n, c = certificate(3, R, F(771, 2000))
    assert (a, d, n, c) == (F(3432000, 9237559), F(771, 4000), 4000, F(7914523, 9237559))
    print("   Theorem A, k=3 R=3/5 y0=771/2000: C <= %s = %.6f" % (c, c))
    a, d, n, c = certificate(3, R, F(2, 5))
    assert (a, d, n, c) == (F(5, 14), F(1, 5), 5, F(6, 7))
    print("   Theorem A, k=3 R=3/5 y0=2/5, ten supplies: C <= %s = %.6f" % (c, c))
    # c < C_2(3/5) = 2 sqrt(2/5) - 2/5, checked without square roots
    assert (c + F(2, 5)) ** 2 < 4 * F(2, 5)
    Y, W, n, c = lemma7(3, R, F(2, 5), F(3, 5), F(2, 25))
    assert (Y, W, n, c) == (F(21, 55), F(241, 1375), 5, F(49393, 57750))
    print("   Lemma 7, k=3 R=3/5 y0=2/5 a=3/5 s=2/25, fifteen supplies: Y0=%s U0=%s C <= %s = %.6f"
          % (Y, W, c, c))
    print("   Theorem B with y rounded to 3 digits and s to 4 digits:")
    for k in (3, 4, 5):
        out = []
        for R in (F(1, 2), F(11, 20), F(3, 5), F(31, 50)):
            v, y, _, s = V(float(R), k)
            y0, s0 = F(round(1000 * y), 1000), F(round(10000 * s), 10000)
            l0 = (1 - y0 / (k - 1)) ** (k - 1) - 1 + y0
            a = (R - y0) / (1 - R - l0)
            Y, W, n, c = lemma7(k, R, y0, a, s0)
            assert Y == y0 and W == a * (y0 - l0) - (1 - R) * s0 and abs(c - v) < 1e-5
            out.append("R=%.2f: %.6f" % (R, c))
        print("   k=%d  %s" % (k, "  ".join(out)))


def part6():
    print("6. Dependence on k at fixed R")
    ks = (2, 3, 4, 5, 10, 50, INF)
    for R in (0.3, 0.5, 0.6, 0.63):
        u = [U(R, k)[0] for k in ks]
        assert all(p > q for p, q in zip(u, u[1:]))
        print("   R=%.2f  U_k, k=2,3,4,5,10,50,online: %s" % (R, " ".join("%.5f" % x for x in u)))
        v = [V(R, k)[0] for k in ks[1:]]
        print("           V_k, k=3,4,5,10,50,online:   %s" % " ".join("%.5f" % x for x in v))


def explicit_lp(n, a, s, R, drops):
    """Linear program for the explicit instance with weights a, 1, s and k = len(drops) + 2.

    One variable per edge and state of information, one robustness constraint for every
    sequence of dropped sets, and no symmetry assumption. For s = 0 the supplies S are left out.
    Returns (number of variables, index of C, rows), where a row is ({variable: coefficient}, bound).
    """
    A, B, S = ([(t, i) for i in range(n)] for t in "ABS")
    w = {"A": a, "B": F(1), "S": s}
    var = {}

    def stage(state, demands):
        return [(var.setdefault((state, q, j), len(var)), (state, q), j)
                for q, nb in enumerate(demands) for j in nb]

    one = stage("one", [A + B] * n)
    two = stage("two", [B + S] * n) if s else []
    leaves = [("truth", one + two + stage("truth", [[j] for j in B]))]
    if s:
        leaves.append(("threat 2", one + two + stage("threat 2", [[j] for j in S])))

    def descend(history, left, edges, i):
        if i == len(drops):
            leaves.append(("threat 1", edges + stage(("end", history), [[j] for j in left])))
            return
        edges = edges + stage(("drop", history), [left] * drops[i])
        for T in combinations(left, drops[i]):
            descend(history + (T,), [j for j in left if j not in T], edges, i + 1)

    descend((), A, one, 0)
    c, rows = len(var), {}
    for number, (kind, edges) in enumerate(leaves):
        groups, value = {}, {}
        for v, demand, j in edges:
            groups.setdefault(("supply", j), []).append(v)
            groups.setdefault(("demand", demand), []).append(v)
            value[v] = -w[j[0]]
        for g in groups.values():
            rows[tuple(sorted(g))] = ({v: F(1) for v in g}, F(1))
        if kind == "truth":
            rows["truth"] = ({**value, c: n * (1 + a + s)}, F(0))
        else:
            rows[kind, number] = (value, -R * n * (1 + a + (s if kind == "threat 2" else 0)))
    return c + 1, c, list(rows.values())


def solve(N, c, rows):
    """Floating-point optimum and an exact upper bound from the rounded dual solution."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    I, J, X = zip(*((i, j, float(x)) for i, (r, _) in enumerate(rows) for j, x in r.items()))
    obj = [0.0] * N
    obj[c] = -1.0
    res = linprog(obj, A_ub=coo_matrix((X, (I, J)), shape=(len(rows), N)).tocsr(),
                  b_ub=[float(b) for _, b in rows], bounds=(0, None), method="highs-ds")
    assert res.status == 0
    # weak duality; every variable lies in [0, 1], so a positive residual costs at most itself
    residual, bound = [F(0)] * N, F(0)
    residual[c] = F(1)
    for (r, b), t in zip(rows, res.ineqlin.marginals):
        t = F(max(0.0, -t)).limit_denominator(10 ** 7)
        bound += t * b
        for j, x in r.items():
            residual[j] -= t * x
    return -res.fun, bound + sum(x for x in residual if x > 0)


def symmetric_solution(n, a, s, R):
    """k = 3, one dropped supply: the symmetric solution in the variable order of explicit_lp."""
    y0 = F(2, n)
    Y, W, _, c = lemma7(3, R, y0, a, s)
    x = ([(1 - Y) / n] * n + [Y / n] * n) * n
    if s:
        x += ([W / n] * n + [(1 - W) / n] * n) * n
        x += [1 - Y - W] * n + [W] * n
    else:
        x += [1 - Y] * n
    return x + [F(1, n)] * n + [Y - F(1, n)] * (n * (n - 1)) + [c]


def part7():
    print("7. Linear programs on explicit instances, no symmetry assumed (scipy)")
    R = F(3, 5)
    for a, s, target in ((F(5, 9), F(0), F(6, 7)), (F(3, 5), F(2, 25), F(49393, 57750))):
        N, c, rows = explicit_lp(5, a, s, R, [1])
        value, bound = solve(N, c, rows)
        x = symmetric_solution(5, a, s, R)
        assert len(x) == N and min(x) >= 0 and x[c] == target
        assert all(sum(q * x[j] for j, q in r.items()) <= b for r, b in rows)
        assert bound == target and abs(value - target) < 1e-7
        print("   k=3 n=5 a=%s s=%s: %d variables, %d rows, optimum exactly %s = %.6f"
              " (exact primal and dual solutions)" % (a, s, N, len(rows), target, target))
    for k, n, a, s in ((3, 4, F(1, 2), F(0)), (3, 6, F(7, 10), F(0)), (3, 4, F(1, 2), F(1, 10)),
                       (3, 5, F(5, 9), F(2, 25)), (4, 6, F(3, 5), F(2, 25))):
        drops = [1] * (k - 2)
        # threat 1 is linear in Y: loss(Y) = p Y - q
        q = -loss_sizes(F(0), n, drops)
        p = loss_sizes(F(1), n, drops) + q
        Y = (R * (1 + a) - a * (1 + q)) / (1 - a * p)
        W = R * (1 + a + s) - a - s - (1 - a) * Y
        f = 1 - (a * Y + s * W) / (1 + a + s)
        N, c, rows = explicit_lp(n, a, s, R, drops)
        value, bound = solve(N, c, rows)
        assert abs(value - f) < 1e-7
        print("   k=%d n=%d a=%s s=%s: LP %.6f  formula %.6f" % (k, n, a, s, value, f))


def loss_sizes(y, n, drops):
    """The loss for drops given as numbers of supplies."""
    fractions, left = [], n
    for t in drops:
        fractions.append(F(t, left))
        left -= t
    return loss(y, fractions)


def lp_r3(n, r):
    """Factor-revealing linear program of [R3], Section 5.2, for 2n arrivals."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    Y, N = {}, 2 * n
    for t in range(n):
        for i in range(t, n):
            Y[i, t] = N
            N += 1
    c, N = N, N + 1
    I, J, V, rhs = [], [], [], []

    def add(coef, r_):
        for j, v in coef.items():
            I.append(len(rhs)); J.append(j); V.append(v)
        rhs.append(r_)

    def bar(t):   # load of the advised vertex of step t
        return {**{n + i: 1.0 for i in range(t)}, t: 1.0}

    def low(t):   # load of the vertex dropped beside it
        return {n + i: 1.0 for i in range(t + 1)}

    def minus(p, q):
        out = dict(p)
        for j, v in q.items():
            out[j] = out.get(j, 0) - v
        return out

    total = {j: -1.0 for j in Y.values()}
    cons = {c: 2.0 * n}
    for t in range(n):
        add({t: 1.0, n + t: 2.0 * n - 2 * t - 1}, 1)
        add(bar(t), 1)
        add(low(t), 1)
        if t < n - 1:
            add(minus(bar(t), bar(t + 1)), 0)
        add({Y[i, t]: 1.0 for i in range(t, n)}, 1)
        for i in range(t, n):
            L = {**bar(i), **{Y[i, s]: 1.0 for s in range(t + 1)}}
            add(L, 1)
            if i < n - 1:
                add(minus(L, {**bar(i + 1), **{Y[i + 1, s]: 1.0 for s in range(t + 1)}}), 0)
        for part in (bar(t), low(t)):
            for j, v in part.items():
                total[j] = total.get(j, 0) - v
        for j, v in bar(t).items():
            cons[j] = cons.get(j, 0) - v
    add(total, -2 * n * r)
    add(cons, n)
    obj = [0.0] * N
    obj[c] = -1.0
    A = coo_matrix((V, (I, J)), shape=(len(rhs), N)).tocsr()
    s = linprog(obj, A_ub=A, b_ub=rhs, bounds=[(0, 1)] * N, method="highs")
    assert s.status == 0
    return -s.fun


def part8(long):
    print("8. Comparison with the linear program of [R3] (scipy, numerical)")
    margin = 9
    for k in range(3, 22):
        for R in (0.5, 0.55, 0.6, 0.63, Rk(k)):
            if R <= Rk(k):
                margin = min(margin, lp_r3(k // 2, R) - V(R, k)[0])
    assert margin > 0
    print("   k=3..21, R in {0.5, 0.55, 0.6, 0.63, R_k}: LP(n=floor(k/2)) - V_k >= %.4f" % margin)
    for R in (0.63, None):
        for k in range(22, 61, 2):
            r = R or Rk(k)
            p, v = lp_r3(k // 2, r), V(r, k)[0]
            if p < v:
                print("   first even k with LP below V_k at R=%s: k=%d (LP %.4f, V_k %.4f)"
                      % (R or "R_k", k, p, v))
                break
    print("   online, printed values of [R3] (Table 1, n=1000) against V, U and C_2:")
    for R, v in ((0.5, 1.0), (0.525, 0.974), (0.55, 0.944), (0.575, 0.908), (0.6, 0.862), (0.625, 0.788)):
        print("   R=%.3f  [R3] %.3f  V %.4f  U %.4f  C_2 %.4f" % (R, v, V(R, INF)[0], U(R, INF)[0], C2(R)))
    if long:
        for R in (0.6075, 0.61, 0.6125):
            print("   online R=%.4f: LP(n=200) %.4f, V %.4f, U %.4f"
                  % (R, lp_r3(200, R), V(R, INF)[0], U(R, INF)[0]), flush=True)


if __name__ == "__main__":
    for part in (part1, part2, part2b, part3, part4, part5, part6):
        part()
    try:
        import scipy  # noqa: F401
    except ImportError:
        print("7., 8. skipped (scipy not available)")
    else:
        part7()
        part8("--long" in sys.argv)
    print("All checks passed.")
