"""Checks for the quantum hypergrid monotonicity tester (adversary solution of Theorem 1).

(a) Feasibility: on [3]^2 and [3]^3, for every monotone f and sampled non-monotone g, with E_g the set of
    all violating edges of the fully augmented hypergrid (pairs x < y differing in one coordinate,
    g(x) = 1, g(y) = 0), the matrices X_x = Y_x + Z_x satisfy sum_{x: f(x) != g(x)} X_x[f, g] = 1 exactly.
(b) Lemma 2: for monotone f on [n]^d, the number M_f of (0,1)-edges of the fully augmented hypergrid
    equals 2 sum_x f(x) S(x) with S(x) = sum_i (x_i - (n+1)/2), and M_f <= 2 N sqrt(d (n^2 - 1) / 12).
    Checked on all monotone functions of [3]^2, [3]^3, [4]^2 and on threshold-of-sum functions up to
    [6]^6, where the bound is within a constant factor of tight.
(c) The parameter choice of Theorem 1 balances the two sides: exact arithmetic of the objective.
"""
import itertools
import math
import random
from fractions import Fraction as Fr

rng = random.Random(8122026)


def grid(n, d):
    return list(itertools.product(range(1, n + 1), repeat=d))


def edges(n, d):
    pts = grid(n, d)
    out = []
    for x in pts:
        for i in range(d):
            for v in range(x[i] + 1, n + 1):
                out.append((x, x[:i] + (v,) + x[i + 1:]))
    return out


def monotone_functions(n, d):
    """All monotone f on [n]^d, by backtracking in lexicographic order (every predecessor comes first)."""
    pts = grid(n, d)
    preds = {p: [p[:i] + (p[i] - 1,) + p[i + 1:] for i in range(d) if p[i] > 1] for p in pts}
    res, f = [], {}

    def rec(k):
        if k == len(pts):
            res.append(dict(f))
            return
        p = pts[k]
        lo = max((f[q] for q in preds[p]), default=0)
        for v in range(lo, 2):
            f[p] = v
            rec(k + 1)
        del f[p]

    rec(0)
    return res


def check_feasibility(n, d, samples):
    pts, E = grid(n, d), edges(n, d)
    mons = monotone_functions(n, d)
    count = 0
    for _ in range(samples):
        g = {p: rng.randint(0, 1) for p in pts}
        Eg = [(x, y) for x, y in E if g[x] == 1 and g[y] == 0]
        if not Eg:
            continue
        m = len(Eg)
        deg = {p: 0 for p in pts}
        for x, y in Eg:
            deg[x] += 1
            deg[y] += 1
        for f in mons:
            # Y part: sum over x with f(x) != g(x) of deg_g(x)/m ; Z part: -[e is a (0,1)-edge of f]/m at lower end x
            tot = Fr(0)
            for p in pts:
                if f[p] != g[p]:
                    tot += Fr(deg[p], m)
            for x, y in Eg:
                if f[x] == 0 and f[y] == 1 and f[x] != g[x]:
                    tot -= Fr(1, m)
            assert tot == 1, (n, d)
            count += 1
    return len(mons), count


def mf_bound(n, d, f):
    pts, N = grid(n, d), n ** d
    M = sum(1 for x, y in edges(n, d) if f[x] == 0 and f[y] == 1)
    S2 = sum(f[x] * sum(2 * xi - (n + 1) for xi in x) for x in pts)  # = 2 * sum f S
    assert M == S2, "identity M_f = 2 sum f S"
    bound = 2 * N * math.sqrt(d * (n * n - 1) / 12)
    assert M <= bound + 1e-9
    return M / (N * n * math.sqrt(d))


def main():
    for n, d, s in ((3, 2, 300), (3, 3, 40)):
        k, c = check_feasibility(n, d, s)
        print(f"(a) [{n}]^{d}: {k} monotone functions, {c} (f, g) pairs, constraint = 1 exactly")
    worst = 0.0
    for n, d in ((3, 2), (3, 3), (4, 2)):
        for f in monotone_functions(n, d):
            worst = max(worst, mf_bound(n, d, f))
    for n, d in ((4, 4), (5, 5), (6, 6)):
        pts = grid(n, d)
        for t in range(d, n * d + 1):
            f = {x: int(sum(x) >= t) for x in pts}
            worst = max(worst, mf_bound(n, d, f))
    print(f"(b) max M_f / (N n sqrt d) = {worst:.4f} <= 1/sqrt(3) = {1/math.sqrt(3):.4f}")
    assert worst <= 1 / math.sqrt(3) + 1e-12
    # (c) objective: f-side N/K + N b/L, g-side A (a K + L); K = sqrt(N/(A a)), L = sqrt(N b / A)
    for N, A, a, b in ((Fr(10**6), Fr(3, 10**5), Fr(8), Fr(50)), (Fr(4096), Fr(1, 100), Fr(2), Fr(7))):
        K, L = math.sqrt(N / (A * a)), math.sqrt(N * b / A)
        fs, gs = float(N) / K + float(N * b) / L, float(A) * (float(a) * K + L)
        target = math.sqrt(float(N * A)) * (math.sqrt(a) + math.sqrt(b))
        assert abs(fs - target) < 1e-6 * target and abs(gs - target) < 1e-6 * target
    print("(c) balanced objective equals sqrt(N A)(sqrt a + sqrt b)")


if __name__ == "__main__":
    main()
