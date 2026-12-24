"""Checks for README.md, Theorem 13: waiting for the news against the exact best plan, the bound of part 2, and the rule for two narrow places against all plans."""
import functools, itertools
import numpy as np
from check_queue import best
def wait_for_news(r, tau, e, T, d):
    c, go = T - tau - e, T > tau + e; a = r + d; cost = int(T[~go].sum()); left, wait, t = set(np.flatnonzero(go)), set(), 0
    while left or wait:
        new = {j for j in left if a[j] == t}; wait |= new; left -= new
        for j in [j for j in wait if t - a[j] >= c[j]]: wait.remove(j); cost += t + T[j] - r[j]
        if wait: j = max(wait, key=lambda j: (a[j] + c[j], j)); wait.remove(j); cost += t + tau + e[j] - r[j]
        t += 1
    return cost
def part1():
    g = np.random.default_rng(3); worst = 0
    for _ in range(3000):
        n = int(g.integers(1, 16)); tau = int(g.integers(1, 8)); d = int(g.integers(0, 25)); r = g.integers(0, g.integers(1, 14), n); e = g.integers(0, 4, n); T = (tau + e + g.integers(-1, g.choice([6, 60]), n)).clip(1)
        q = wait_for_news(r, tau, e, T, d) / best(r, np.full(n, tau), e, T); assert q <= 2 + d / tau + 1e-9; worst = max(worst, q / (2 + d / tau))
    print(f"waiting for the news, 3000 random demands: at most {worst:.2f} of the bound")
def part2():
    for k, L in itertools.product(range(2, 9), range(1, 9)):   # least cost of N vehicles sent out: latest starts, no idle slot
        for N in range(k * L + 1):
            starts = sorted([i for i in range(L) for _ in range(k)])[::-1][:N]; true = N * (N - 1) / 2 - sum(starts); assert true >= N * N * (1 + 1 / k) / 2 - N * L - 1e-9
        assert .75 * k * L * L * (.375 * (k + 1) - 1) >= k * k * L * L / 25
    print("part 2: cost of the vehicles sent out and the constant 1/25 hold for k, L up to 8")
def part3():
    g = np.random.default_rng(4)
    for _ in range(400):
        H = 7; A = [tuple(int(v) for v in g.integers(0, 3, 3) * (g.random(3) < .6)) for _ in range(H)]; states = {(0, 0, 0)}; m = (0, 0, 0)
        for x in A:
            nxt = set()
            for s in states:
                a, b, f = (u + v for u, v in zip(s, x))
                for p, q in itertools.product((None, 0, 2), (None, 1, 2)):
                    v = [a, b, f]
                    for i in (p, q):
                        if i is not None: v[i] -= 1
                    if min(v) >= 0: nxt.add(tuple(v))
            states = nxt; a, b, f = (u + v for u, v in zip(m, x)); f -= (a == 0) + (b == 0); m = (max(a - 1, 0), max(b - 1, 0), max(f, 0)); assert m in states and sum(m) == min(map(sum, states))
    print("two narrow places: least number waiting in every slot among all plans, 400 random demands")
if __name__ == "__main__": part1(); part2(); part3()
