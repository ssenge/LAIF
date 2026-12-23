"""Winner-take-all without history (NO_HISTORY.md): outputs y, inhibitors s and g_1..g_r with thresholds T_1 = 2 < T_2 < ...

python no_history.py [runs]   exact check of the noiseless chain, then runs of the sigmoid network from random states."""
from itertools import product
from math import ceil, floor, log, log2
import sys
import numpy as np


def dyadic(n):
    return [2 ** j for j in range(1, floor(log2(n)) + 1)]


def few(n, r):
    R = max(log2(n), 1) ** (1 / r)
    return sorted({max(2, ceil(2 ** (R ** j) - 1e-9)) for j in range(r)})


class Net:
    def __init__(self, n, T, gamma):
        self.n, self.T, self.G = n, np.array(T), gamma
        x = [-log(t - 1) for t in T]                       # potential for the survival probability 1/T_j
        self.wg = np.array([gamma - x[0]] + [x[j] - x[j + 1] for j in range(len(T) - 1)])
        assert T[0] == 2 and (self.wg >= 0).all()

    def pots(self, x, y, s, g):
        G, k = self.G, y.sum()
        return 4 * G * x + 2 * G * y - 2 * G * s - self.wg @ g - 3 * G, G * k - G / 2, G * k - G * self.n * g[0] - G * self.T + G / 2

    def step(self, rng, x, y, s, g):
        f = lambda v: 1 / (1 + np.exp(-np.clip(v, -700, 700)))
        a, b, c = self.pots(x, y, s, g)
        return (rng.random(self.n) < f(a)).astype(int), int(rng.random() < f(b)), (rng.random(len(g)) < f(c)).astype(int)


def check_chain(n):
    """Every state: the potentials have the signs, and the survival probabilities the values, of the rules in the page."""
    for T in (dyadic(n), few(n, 1), few(n, 2)):
        net = Net(n, T, 50.0)
        for x in product((0, 1), repeat=n):
            for y in product((0, 1), repeat=n):
                for s in (0, 1):
                    for lev in range(len(T) + 1):
                        if lev and not s:
                            continue
                        x_, y_, g = np.array(x), np.array(y), np.array([1] * lev + [0] * (len(T) - lev))
                        a, b, c = net.pots(x_, y_, s, g)
                        k = y_.sum()
                        assert (b > 0) == (k >= 1) and abs(b) >= 25
                        assert ((c > 0) == ((k >= net.T) & (lev == 0))).all() and (abs(c) >= 25).all()
                        for i in range(n):
                            if x[i] and y[i] and lev:
                                assert abs(1 / (1 + np.exp(-a[i])) - 1 / T[lev - 1]) < 1e-9
                            else:
                                assert abs(a[i]) >= 50 - 1e-9
                                assert (a[i] > 0) == bool(x[i] and (y[i] or not s))


def run(rng, net, x, ts, limit):
    n, m = net.n, x.sum()
    y, s, g = rng.integers(0, 2, n), int(rng.integers(2)), rng.integers(0, 2, len(net.T))
    old, since = None, 0
    for t in range(limit):
        ok = y.sum() == min(1, m) and (y <= x).all()
        key = y.tobytes()
        if not ok or key != old:
            since = t
        old = key
        if ok and t - since >= ts:
            return since
        y, s, g = net.step(rng, x, y, s, g)
    return None


if __name__ == "__main__":
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    for n in (2, 3, 4, 5):
        check_chain(n)
    print("rules checked for every state, n = 2..5")
    rng = np.random.default_rng(1)
    for n in (2, 3, 17, 256, 4096, 65536):
        for name, T in [("log n", dyadic(n))] + [(f"r={r}", few(n, r)) for r in (1, 2, 3, 4)]:
            net, ts, times = Net(n, T, 60.0), 200, []
            for q in range(runs):
                m = [n, 1, 0, max(1, n // 2), min(n, 2)][q % 5]
                x = np.zeros(n, int); x[rng.permutation(n)[:m]] = 1
                times.append(run(rng, net, x, ts, 4000))
            bad = times.count(None)
            full = [t for q, t in enumerate(times) if q % 5 == 0 and t is not None]
            print(f"n={n:6d} {name:6s} inhibitors {len(T) + 1:3d}  failed {bad}/{runs}  mean time, all inputs firing {np.mean(full):6.1f}, max of all {max(t for t in times if t is not None)}", flush=True)
