"""Exact check of the tail bounds for the approximate spike counter.

The counter level Z starts at c after s spikes. Each later spike that is not ignored raises
the level from j to j + 1 with probability 1 / (1 + alpha^j). After each increment the next W
spikes are ignored, and W0 spikes are ignored at the start. The estimate at level k is
N(k) = (alpha^k - 1) / a with alpha = 1 + a.

For each delta the script takes a = 1 / (6 ln(2 / delta)) and the parameters c, s of the note,
computes the exact distribution of Z for every n up to n_max by dynamic programming, and
asserts
  (a) P(N(Z) > 8 n) + P(N(Z) < n / 8) <= delta for every n >= s,
      with no ignored spikes for the first event and all windows fully used for the second,
  (b) the two bounds exp(-0.179 / a) and exp(-1 / (4 a)) of the note on the two events,
  (c) the tail bounds for sums of geometric variables that the proof uses, on the exact
      distribution of S_k (the number of attempts needed to reach level k).
"""
import csv, math, os
import numpy as np


def params(delta, W, W0):
    a = 1 / (6 * math.log(2 / delta))
    al = 1 + a
    N = lambda k: (al ** k - 1) / a
    need = max(16 + 8 * W0, 5 * (W + 1) / a, 1 / a)
    c = 1
    while N(c) < need:
        c += 1
    s = 2 ** int(math.log2(N(c)))                     # largest power of two <= N(c)
    assert al ** c >= 2 and s <= N(c) <= 2 * s
    return a, al, N, c, s


def run(delta, W, W0, n_max):
    a, al, N, c, s = params(delta, W, W0)
    top = c
    while N(top) <= 8 * n_max:
        top += 1
    L = top - c + 1                                   # levels c .. top, top absorbing
    lev = np.arange(c, top + 1)
    Nv = (al ** lev - 1) / a
    p = 1 / (1 + al ** lev.astype(float))
    p[-1] = 0.0
    free = np.zeros(L); free[0] = 1.0                 # no ignored spikes
    slow = np.zeros((W + 1, L)); slow[0, 0] = 1.0     # every window fully used
    worst = (0.0, 0.0)
    geo_checked = 0
    for n in range(s + 1, n_max + 1):
        up = free * p
        free = free - up
        free[1:] += up[:-1]
        if n - s > W0:
            new = np.zeros_like(slow)
            new[:-1] += slow[1:]
            up = slow[0] * p
            new[0] += slow[0] - up
            new[W, 1:] += up[:-1]
            slow = new
        hi = np.searchsorted(Nv, 8 * n, side="right")  # first level with N > 8 n
        lo = np.searchsorted(Nv, n / 8, side="left")   # first level with N >= n / 8
        p_over = free[hi:].sum()
        p_under = slow[:, :lo].sum()
        assert p_over + p_under <= delta, (delta, n, p_over, p_under)
        assert p_over <= math.exp(-0.179 / a) and p_under <= math.exp(-1 / (4 * a))
        worst = (max(worst[0], p_over), max(worst[1], p_under))
        if n % 97 == 0:                                # tail bounds for geometric sums
            m = n - s
            cdf = np.cumsum(free[::-1])[::-1]          # cdf[i] = P(Z >= c + i) = P(S_{c+i} <= m)
            for i in range(1, L - 1, 7):
                mu = i + (al ** (c + i) - al ** c) / a
                pmin = 1 / (1 + al ** (c + i - 1))
                lam = m / mu
                rate = pmin * mu * (lam - 1 - math.log(lam))
                if lam <= 1:
                    assert cdf[i] <= math.exp(-rate) + 1e-12
                else:                                  # P(S >= m + 1) <= P(S >= m) bound
                    assert 1 - cdf[i] <= math.exp(-rate) + 1e-12
                geo_checked += 1
    return a, c, s, top, worst, geo_checked


def main():
    rows = []
    for delta, W, W0, n_max in [(0.25, 4, 4, 40000), (0.1, 8, 8, 60000), (0.01, 8, 8, 120000),
                                (0.01, 24, 16, 200000), (1e-4, 16, 16, 300000)]:
        a, c, s, top, worst, g = run(delta, W, W0, n_max)
        print(f"delta={delta:g} W={W} W0={W0}: a={a:.4f} c={c} s={s} levels up to {top}, "
              f"n up to {n_max}: max P(over)={worst[0]:.2e}, max P(under)={worst[1]:.2e}, "
              f"{g} geometric tail checks")
        rows.append((delta, W, W0, f"{a:.5f}", c, s, top, n_max, f"{worst[0]:.3e}", f"{worst[1]:.3e}"))
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "morris_tail.csv"), "w", newline="") as f:
        csv.writer(f).writerows([("delta", "W", "W0", "a", "c", "s", "top_level", "n_max",
                                  "max_p_over", "max_p_under")] + rows)
    print("all checks passed")


if __name__ == "__main__":
    main()
