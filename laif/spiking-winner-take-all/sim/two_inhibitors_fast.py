"""Winner-take-all with two inhibitors in O(log log n) steps, no history (LOG_LOG_TIME.md).

Outputs: ordinary y_j and special ones: g (4), ticks T_1..T_{2I+1} (4 each), U (1). Inhibitors a, s."""
from math import ceil, log, log2
import sys
import numpy as np


def levels(n):
    B = max(1, ceil(log2(log2(n))))
    K = 8 + 4 * ceil(log(B + 1))
    lv = [(K * 2 ** 2 ** b, 2.0 ** (-2 ** b) / 2) for b in range(B - 1, -1, -1)]
    lv = [(t, q) for t, q in lv if t <= n]
    return lv + [(2, .5)] * (ceil(log2(2 * K)) + 2)


class Net:
    def __init__(self, n, gamma):
        self.n, self.lv, G = n, levels(n), gamma
        I = len(self.lv)
        self.R = 2 * I + 1                      # ticks T_1, then (evaluate, apply) for every level
        self.S = 4 + 4 * self.R + 1             # special outputs: g, ticks, U
        self.N = n - self.S
        assert self.N > 0
        S, L, tau = self.S, log(8 * self.S - 1), 7 * G
        self.layer = np.r_[np.repeat(np.arange(self.R + 1), 4), self.R + 1]
        kap, bet = L + tau - G, L + tau + G
        lay = self.layer
        # special outputs: bias, own input, self-loop, edges from the layer before, from y, from s, from a
        self.al = np.where(lay == 0, tau - 3 * G, tau)
        self.bz = L + self.al
        self.bet, self.kap, self.tau = bet, kap, tau
        self.A = np.where(lay == 0, L + tau - G, 0)
        self.sig = np.where(lay == 0, n * (L + tau - G) + bet + G, np.where(lay == 1, 4 * kap + bet - L + G, tau + 2 * G))
        # y: excitation from the special outputs
        self.e = np.zeros(S)
        self.e[lay == 1] = 2 * G / 4
        W = (2 * n + 16) * G
        self.Ea = np.full(S, 2 * G)
        for i, (t, q) in enumerate(self.lv):
            self.Ea[lay == 2 + 2 * i] = (W + 2 * G - 2 * G * t) / 4
            self.e[lay == 3 + 2 * i] = (G + log(q / (1 - q))) / 4
        self.Ea[-1] = W
        self.W = W
        self.Cs = np.full(S, 2 * n * G)
        self.Cs[-1] = (2 * n - 1) * G
        assert min(self.e.min(), self.Ea.min(), self.al.min()) >= 0
        self.G = G

    def step(self, rng, xy, xz, y, z, a, s):
        G, k = self.G, y.sum()
        cnt = np.bincount(self.layer, z, self.R + 2)
        prev = np.r_[0, cnt[:-1]][self.layer]
        py = 11 * G * xy + 7 * G * y - 4 * G * a - 5 * G * s + self.e @ z - 10 * G
        pz = self.al * xz + self.bet * z + self.kap * prev + self.A * k - self.sig * s - self.tau * a - self.bz
        pa = 2 * G * k + self.Ea @ z - self.W * s - G
        ps = 2 * G * k + self.Cs @ z - (2 * self.n + 1) * G
        f = lambda v: 1 / (1 + np.exp(-np.clip(v, -700, 700)))
        return ((rng.random(self.N) < f(py)).astype(int), (rng.random(self.S) < f(pz)).astype(int),
                int(rng.random() < f(pa)), int(rng.random() < f(ps)))


def run(rng, net, xy, xz, state, ts, limit):
    y, z, a, s = state
    start = old = None
    for t in range(limit):
        tot = y.sum() + z.sum()
        ok = tot == min(1, xy.sum() + xz.sum()) and (y <= xy).all() and (z <= xz).all()
        key = (y.tobytes(), z.tobytes())
        if not ok:
            start = None
        elif start is None or key != old:
            start = t
        if start is not None and t - start >= ts:
            return start
        old = key
        y, z, a, s = net.step(rng, xy, xz, y, z, a, s)
    return None


if __name__ == "__main__":
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = np.random.default_rng(1)
    print("n, special outputs, steps of one pass | firing ordinary, firing special: runs, no stable winner, mean time, median, largest")
    for n in (2 ** 8, 2 ** 10, 2 ** 13, 2 ** 16):
        net = Net(n, 60.0)
        N, S = net.N, net.S
        for M, r in ((0, 0), (1, 0), (2, 0), (N // 2, S // 2), (N, S), (N, 0), (1, S), (2, S), (0, 1), (0, 2), (0, S)):
            times = []
            for i in range(runs):
                xy, xz = np.zeros(N, int), np.zeros(S, int)
                xy[rng.choice(N, M, replace=False)] = 1
                xz[rng.choice(S, r, replace=False)] = 1
                d = rng.choice([0, .1, .5, .9, 1])
                state = ((rng.random(N) < d).astype(int), (rng.random(S) < rng.choice([0, .1, .5, 1])).astype(int),
                         int(rng.integers(2)), int(rng.integers(2)))
                times.append(run(rng, net, xy, xz, state, 300, 20000))
            done = [t for t in times if t is not None]
            print(n, S, net.R + 5, "|", M, r, ":", runs, runs - len(done),
                  "%.0f %.0f %d" % (np.mean(done), np.median(done), max(done)) if done else "", flush=True)
