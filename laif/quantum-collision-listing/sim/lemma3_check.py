"""Exact check of the per-class steps of Lemma 3 (README) with hypergeometric counts.

K = number of the c members of a class in a uniformly random r-subset of a set of N items, lam = c r / N,
mu = C(c, 2) r (r - 1) / (N (N - 1)). For all 2 <= c <= N, 2 <= r <= N/2 with N <= 120 it asserts
- E C(K, j) <= lam^j / j! for j = 3, 4, and mu >= lam^2 / 8;
- P(K >= 2) >= mu / 11 when lam <= 1, and P(K >= 2) >= 1/352 when lam > 1.
It also samples random class structures, computes P(marked) exactly by dynamic programming over the classes, and
checks: if P(marked) <= 2 eta with eta = 1/1500, then the sum of mu over the classes is at most 1/32. usage: lemma4_check.py [seed]"""
import sys, random
from math import comb


def pmf(N, c, r):
    tot = comb(N, r)
    return [comb(c, k) * comb(N - c, r - k) / tot for k in range(0, min(c, r) + 1)]


def p_unmarked(N, classes, r):
    # number of r-subsets with at most one item per class (singletons are classes of size 1), exact DP
    rest = N - sum(classes)
    ways = [0] * (r + 1); ways[0] = 1
    for c in classes:
        new = ways[:]
        for k in range(r):
            if ways[k]:
                new[k + 1] += ways[k] * c
        ways = new
    good = sum(ways[k] * comb(rest, r - k) for k in range(r + 1) if r - k <= rest)
    return good / comb(N, r)


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    cnt = 0
    for N in range(4, 121):
        for c in range(2, N + 1):
            for r in range(2, N // 2 + 1):
                pm = pmf(N, c, r); lam = c * r / N
                mu = comb(c, 2) * r * (r - 1) / (N * (N - 1))
                assert mu >= lam ** 2 / 8 - 1e-12
                for j, f in ((3, 6), (4, 24)):
                    assert sum(comb(k, j) * p for k, p in enumerate(pm)) <= lam ** j / f + 1e-12
                p2 = sum(pm[2:])
                assert p2 >= (mu / 11 if lam <= 1 else 1 / 352) - 1e-12, (N, c, r)
                cnt += 1
    eta = 1 / 1500; hits = 0
    for _ in range(20000):
        N = rng.randint(200, 3000); r = rng.randint(2, N // 2)
        classes = [rng.randint(2, 6) for _ in range(rng.randint(1, 40))]
        if sum(classes) > N:
            continue
        if 1 - p_unmarked(N, classes, r) <= 2 * eta:
            hits += 1
            assert sum(comb(c, 2) * r * (r - 1) / (N * (N - 1)) for c in classes) <= 1 / 32
    print("ok", cnt, "single-class cases,", hits, "structures below the test threshold")


if __name__ == "__main__":
    main()
