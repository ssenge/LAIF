"""Closure learner driven by amplitude-amplified counterexamples with a virtual-time stop.

Each randomized Grover trial with budget B (iterations uniform in [0, B)) on error mass e succeeds with
probability 1/2 - sin(4 B t) / (4 B sin 2t), sin^2 t = e; on success the counterexample is drawn from D
restricted to the error region. Cost of a trial = B queries (two oracle calls per iteration are a constant).
Checks: failure rate of one run <= delta0 and cost / (d / sqrt(eps)) stays bounded as eps shrinks.
"""
import math
import random
import sys

import numpy as np


def p_success(B, e):
    if e <= 0:
        return 0.0
    if e >= 1:
        return 1.0
    t = math.asin(math.sqrt(e))
    return 0.5 - math.sin(4 * B * t) / (4 * B * math.sin(2 * t))


def run_once(cl, err_region, D, d, eps, delta0, rng, lam=2.0, k=6, CV=1.0):
    """One run; cl(S) -> hypothesis, err_region(h) -> boolean mask of points in c minus h."""
    m = CV * 6 * d / (eps * delta0)
    S = []
    h = cl(S)
    V = 0.0
    cost = 0
    while True:
        mask = err_region(h)
        e = float(D[mask].sum())
        found = False
        i = 0
        while not found:
            B = math.ceil(lam ** i)
            for _ in range(k):
                cost += B
                V += B * B
                if V >= m:
                    return h, e, cost
                if rng.random() < p_success(B, e):
                    idx = np.flatnonzero(mask)
                    x = int(rng.choice(idx, p=D[idx] / D[idx].sum()))
                    S.append(x)
                    h = cl(S)
                    found = True
                    break
            i += 1


def intervals(n, rng):
    """Intervals on [0, n): d = 2. Target random interval, D skewed."""
    a, b = sorted(rng.integers(0, n, size=2))
    target = np.zeros(n, bool)
    target[a:b + 1] = True
    D = rng.dirichlet(np.full(n, 0.3))

    def cl(S):
        h = np.zeros(n, bool)
        if S:
            h[min(S):max(S) + 1] = True
        return h

    return cl, (lambda h: target & ~h), D, 2


def boxes(n, rng):
    """Axis-parallel rectangles on an n x n grid: d = 4."""
    xs = sorted(rng.integers(0, n, size=2))
    ys = sorted(rng.integers(0, n, size=2))
    target = np.zeros((n, n), bool)
    target[xs[0]:xs[1] + 1, ys[0]:ys[1] + 1] = True
    target = target.ravel()
    D = rng.dirichlet(np.full(n * n, 0.3))

    def cl(S):
        h = np.zeros((n, n), bool)
        if S:
            r = [s // n for s in S]
            c = [s % n for s in S]
            h[min(r):max(r) + 1, min(c):max(c) + 1] = True
        return h.ravel()

    return cl, (lambda h: target & ~h), D, 4


def all_subsets(d, eps, rng):
    """All subsets of d light points plus a heavy point (perturbed delta), VC dim d (heavy point label 0)."""
    n = d + 1
    D = np.full(n, 8 * eps / d)
    D[0] = 1 - 8 * eps
    target = np.zeros(n, bool)
    target[1:] = rng.random(d) < 0.5

    def cl(S):
        h = np.zeros(n, bool)
        h[S] = True
        return h

    return cl, (lambda h: target & ~h), D, d


def main():
    rng = np.random.default_rng(1)
    random.seed(1)
    delta0 = 0.1
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    for name in ["intervals", "boxes", "subsets"]:
        means = []
        for eps in [1e-2, 1e-3, 1e-4]:
            fails, ratios = 0, []
            for _ in range(trials):
                if name == "intervals":
                    cl, er, D, d = intervals(400, rng)
                elif name == "boxes":
                    cl, er, D, d = boxes(30, rng)
                else:
                    cl, er, D, d = all_subsets(16, eps, rng)
                h, e, cost = run_once(cl, er, D, d, eps, delta0, rng)
                fails += e > eps
                ratios.append(cost / (d / math.sqrt(eps)))
            ratios = np.array(ratios)
            print(f"{name:9s} eps={eps:.0e} fail={fails / trials:.3f} cost/(d/sqrt eps): mean={ratios.mean():.1f} "
                  f"p90={np.quantile(ratios, 0.9):.1f}")
            assert fails / trials <= delta0 + 3 * math.sqrt(delta0 / trials), "failure rate above delta0"
            means.append(ratios.mean())
        # cost / (d / sqrt eps) must stay flat while eps shrinks by a factor 100 (a polylog(1/eps) factor would grow)
        assert max(means) <= 1.5 * min(means), f"{name}: cost ratio not flat {means}"


if __name__ == "__main__":
    main()
