"""Exact success probabilities of small networks with one auxiliary neuron (ONE_NEURON_GENERAL.md)."""
from math import floor, log
import sys
import time
import numpy as np


def success(n, T, S, wxy, wyy, way, by, wxa, wya, waa, ba):
    """Minimum over inputs and initial states of P(some t <= T is valid and unchanged up to t + S)."""
    f = lambda z: 1 / (1 + np.exp(-np.clip(z, -500, 500)))
    Y = np.array([[y >> i & 1 for i in range(n)] for y in range(2 ** n)], float)
    worst = 1.0
    for X in range(2 ** n):
        x = Y[X]
        P = np.zeros((2 ** n, 2, 2 ** n, 2))
        for a in (0, 1):
            py = f(x @ wxy + Y @ wyy + a * way - by)
            pa = f(x @ wxa + Y @ wya + a * waa - ba)
            out = np.prod(np.where(Y[None, :, :] == 1, py[:, None, :], 1 - py[:, None, :]), axis=2)
            P[:, a, :, 0] = out * (1 - pa)[:, None]
            P[:, a, :, 1] = out * pa[:, None]
        valid = [0] if X == 0 else [1 << i for i in range(n) if X >> i & 1]
        # stay[r][v, a]: probability that the outputs v are unchanged for r more steps
        K = {v: P[v][:, v, :] for v in valid}
        stay = np.zeros((S + 1, 2 ** n, 2))
        for v in valid:
            stay[0, v] = 1
            for r in range(1, S + 1):
                stay[r, v] = K[v] @ stay[r - 1, v]
        # g[c][v, a]: success probability at time t if the outputs have been v for c steps already; new windows start up to T
        # a window that starts at time t0 <= T succeeds once it has S unchanged steps
        # value at time T for a window of age c (start T - c): stay[S - c]
        val = {c: stay[max(S - c, 0)] for c in range(T + 1)}
        for t in range(T - 1, -1, -1):
            new = {}
            for c in range(t + 1):
                fresh = np.einsum("yazb,zb->ya", P, val[0])
                g = fresh.copy()
                for v in valid:  # the same outputs again: age c + 1 instead of a fresh start
                    g[v] += K[v] @ (val[c + 1][v] - val[0][v])
                    if c >= S:
                        g[v] = 1
                new[c] = g
            val = new
        worst = min(worst, val[0].min())
    return worst


def two_inputs(gamma, ts):
    wxy = 2 * gamma * np.eye(2)
    return success(2, 2, ts, wxy, np.zeros((2, 2)), np.array([0, -2 * gamma]), np.full(2, gamma),
                   np.array([2 * gamma, 0]), np.zeros(2), 0.0, gamma)


if __name__ == "__main__":
    assert two_inputs(log(3 * 102 / 0.01), 100) >= 0.99
    print("n = 2: success probability %.5f for ts = 100" % two_inputs(log(3 * 102 / 0.01), 100))
    rng = np.random.default_rng(1)
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 20
    n = 3
    for T in (2, 3, 4):
        S = floor(5 * T * log(2 * T)) + 1
        for sign in (-1, 1):
            stop, best, runs = time.time() + seconds, 0.0, 0
            while time.time() < stop:
                scale = rng.choice([2, 5, 10])
                q = [abs(rng.normal(0, scale, (n, n))) + scale * np.eye(n), abs(rng.normal(0, scale, (n, n))),
                     sign * abs(rng.normal(0, scale, n)), rng.normal(scale, scale, n),
                     rng.normal(0, scale, n), rng.normal(0, scale, n), rng.normal(0, scale), rng.normal(0, scale)]
                cur = success(n, T, S, *q)
                for _ in range(400):
                    z = [w + rng.normal(0, scale / 4, np.shape(w)) * (rng.random(np.shape(w)) < .3) for w in q]
                    z[0], z[1], z[2] = np.maximum(z[0], 0), np.maximum(z[1], 0), sign * np.maximum(sign * z[2], 0)
                    v = success(n, T, S, *z)
                    runs += 1
                    if v >= cur:
                        cur, q = v, z
                    if time.time() > stop:
                        break
                best = max(best, cur)
            assert best <= 0.5
            print("n = 3, tc = %d, ts = %d, %s: %d networks, largest worst-case success probability %.4f"
                  % (T, S, "inhibitory" if sign < 0 else "excitatory", runs, best))
