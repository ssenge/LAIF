"""Checks for README.md, Theorem 12: go and see against the exact best plan (assignment problem), and the examples of parts 2 and 3 (the cost of the shortest ways in part 3 is the formula of the proof)."""
import numpy as np
from scipy.optimize import linear_sum_assignment
def go_and_see(r, tau, e, T):
    """Total travel time, waiting and patience paid at the queue."""
    n, c = len(r), tau + T - e; go = T > tau + e; a = r + tau; cost = int(T[~go].sum()); left, wait, t, W, P = set(np.flatnonzero(go)), set(), 0, 0, 0
    while left or wait:
        new = {j for j in left if a[j] == t}; wait |= new; left -= new
        for j in [j for j in wait if t - a[j] >= c[j]]: wait.remove(j); cost += t + tau[j] + T[j] - r[j]; P += c[j]; W += c[j]
        if wait: j = max(wait, key=lambda j: (a[j] + c[j], j)); wait.remove(j); cost += t + e[j] - r[j]; W += t - a[j]
        t += 1
    return cost, W, P
def best(r, tau, e, T):
    n = len(r); H = int((r + tau).max()) + n + 1; M = np.full((n, H + n), 1e7)
    for j in range(n): a = r[j] + tau[j]; M[j, a:H] = np.arange(a, H) + e[j] - r[j]; M[j, H + j] = T[j]
    i, k = linear_sum_assignment(M); return M[i, k].sum()
def randoms():
    g = np.random.default_rng(2); worst = 0
    for case in range(3000):
        n = int(g.integers(1, 16)); r = g.integers(0, g.integers(1, 14), n); tau = g.integers(1, g.choice([2, 6, 12]), n); e = g.integers(0, 4, n); T = np.where(g.random(n) < .5, tau + e + g.integers(-1, 6, n), tau + e + g.integers(0, 60, n)).clip(1)
        c, W, P = go_and_see(r, tau, e, T); b = best(r, tau, e, T); assert c <= 5 * b and P <= W; worst = max(worst, c / b)
    print(f"go and see on 3000 random demands: at most {worst:.2f} times the best plan (bound 5)")
def examples():
    for k in (4, 16, 100):
        t = 6; T = int(k ** .5) * t; one = [np.zeros(t, int), np.full(t, t), np.zeros(t, int), np.full(t, T)]; al = [np.tile(v, k) for v in one]
        b1, b2 = best(*one), best(*al) if k < 50 else k * t * T; assert b1 <= 1.5 * t * t and b2 <= k * t * T
        low = min(max(((1 - x) * t * T) / (1.5 * t * t), (k * t * x) ** 2 / 2 / (k * t * T)) for x in np.linspace(0, 1, 3001)); assert abs(low - 2 / 9 * k ** .5) < 1e-3 * k; print(f"k = {k}: any division at least {low:.2f} times the best plan; go and see: one place {go_and_see(*one)[0] / b1:.2f}" + (f", all {go_and_see(*al)[0] / b2:.2f}" if k < 50 else ""))
    n, L = 10, 60; r = np.r_[np.zeros(n, int), np.arange(1, L + 1)]; tau = np.ones(n + L, int); T = np.r_[np.full(n, n + 1), np.full(L, 10 ** 5)]; e = 0 * r
    short = n * (n + 1) // 2 + sum(1 + max(0, n - 1) for _ in range(L)); print(f"shortest ways, n = {n}, L = {L}: {short / best(r, tau, e, T):.2f} times the best plan, go and see {go_and_see(r, tau, e, T)[0] / best(r, tau, e, T):.2f}")
if __name__ == "__main__": randoms(); examples()
