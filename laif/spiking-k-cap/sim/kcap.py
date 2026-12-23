"""The k-cap process on directed random graphs. Edges out of a vertex are drawn from a generator seeded by the vertex, so they stay the same for the whole run.

  python sim/kcap.py          both tables (some minutes on one core)
"""
import sys
import numpy as np


def step(A, x, sigma, p, seed, tie):
    """The k vertices with the most edges from A. x: positions (n, d), or None for the graph without positions."""
    n = len(tie)
    F = np.zeros(n, dtype=np.float32)
    for a in A:
        u = np.random.Generator(np.random.SFC64([seed, int(a)])).random(n, dtype=np.float32)
        F += u < (p if x is None else np.exp(-((x - x[a]) ** 2).sum(1) / (2 * sigma ** 2)))
    return np.argpartition(-(F + tie), len(A))[:len(A)]


def best_ball(P, r):
    """Largest number of the points P in a ball of radius r around one of them."""
    return max(int((((P - q) ** 2).sum(1) <= r * r).sum()) for q in P)


def geometric(k, n, d, eps, steps, seed):
    r = np.random.default_rng(seed)
    x, sigma = r.random((n, d), dtype=np.float32), k ** (-1 / d + eps)
    A, out = r.choice(n, k, replace=False), []
    for t in range(steps + 1):
        out.append(best_ball(x[A], sigma) / k)
        if t < steps:
            A = step(A, x, sigma, None, seed + 1, r.random(n, dtype=np.float32) * 0.5)
    return sigma, out


def no_positions(k, n, p, steps, seed):
    r = np.random.default_rng(seed)
    A, seen, worst = r.choice(n, k, replace=False), np.zeros(n, bool), 0
    for t in range(steps):
        seen[A] = True
        A = step(A, None, None, p, seed + 1, r.random(n, dtype=np.float32) * 0.5)
        worst = max(worst, int(seen[A].sum()))
    return worst, int(seen.sum())


if __name__ == "__main__":
    print("fraction of A_t in the best ball of radius sigma, t = 0, 1, 2, 3, 4, 8; mean over the seeds, then the smallest at t = 8")
    for d, k, n in ((1, 100, 100_000), (1, 400, 400_000), (2, 100, 100_000), (2, 400, 400_000)):
        for f in (-0.25, 0, 0.25, 0.5, 0.75):
            runs = [geometric(k, n, d, f / d, 8, 10 * s) for s in range(5)]
            m = np.array([o for _, o in runs])
            print(f"d={d} k={k} n={n} eps={f}/d sigma={runs[0][0]:.4f}:", *(f"{v:.2f}" for v in m.mean(0)[[0, 1, 2, 3, 4, 8]]),
                  f"| {m[:, 8].min():.2f}", flush=True)
    print("no positions: largest number of vertices of A_t that fired before, vertices that fired")
    for k, n in ((100, 100_000), (400, 400_000)):
        for p in (0.1, 0.5):
            print(k, n, p, no_positions(k, n, p, 60, 7), flush=True)
