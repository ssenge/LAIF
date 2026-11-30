"""Winner-take-all with two inhibitors and stability time 1 in O(sqrt(log n)) steps.

Network E_{n,s,g} (model of arXiv:1904.12591, Section 2; f(x) = 1/(1+exp(-x)); symmetric, two inhibitors):
  a_1 : weight g from every output, bias g/2                fires iff at least one output fired
  a_2 : weight g from every output, bias (8^s - 1/2) g      fires iff at least 8^s outputs fired
  y_i : weight 3g from x_i, g from itself, -2g from a_1, -ln(2^s - 1) from a_2, bias 2g
So a firing output keeps firing with probability 1/2 after a_1 alone and 2^-s after a_1 and a_2, a silent
output with firing input starts only when a_1 is silent, and s = round(sqrt(log2 n)).
Part 1: ideal chain (threshold rules exact), n up to 2^62, against the same network with s = 1 (halving only).
Part 2: neuron-level simulation.          Run: python sqrt_time.py   (1 core, about two minutes)
"""
import csv
import math
import os
import numpy as np


def ideal(m, s, rng, tmax=10 ** 6):
    """First t with exactly one firing output at t and at t+1, from the configuration where nothing fires."""
    q, theta = 2.0 ** -s, 8 ** s
    k, a1, a2 = 0, False, False
    for t in range(tmax):
        kn = m if not a1 else int(rng.binomial(k, q if a2 else 0.5))
        a1, a2 = k >= 1, k >= theta
        if k == 1 and kn == 1:
            return t
        k = kn
    raise AssertionError("no convergence")


def sig(x):
    return 1.0 / (1.0 + np.exp(-np.clip(x, -700, 700)))


def network(n, s, x, y, a1, a2, g, steps, rng):
    """Neuron-level run; first t with a valid output configuration at t that is unchanged at t+1."""
    w2 = math.log(2 ** s - 1) if s > 1 else 0.0
    m = int(x.sum())
    prev = None
    for t in range(steps):
        k = int(y.sum())
        valid = (k == 1 and bool((y & x).any())) if m > 0 else (k == 0)
        if prev is not None and prev[0] and valid and (prev[1] == y).all():
            return t - 1
        prev = (valid, y.copy())
        pot = 3 * g * x + g * y - 2 * g * a1 - w2 * a2 - 2 * g
        y_new = rng.random(n) < sig(pot)
        a1, a2 = rng.random() < sig(g * k - g / 2), rng.random() < sig(g * k - (8 ** s - 0.5) * g)
        y = y_new
    return None


def main():
    rng = np.random.default_rng(3)
    rows = []
    for L in (9, 16, 25, 36, 49, 62):
        s = round(math.sqrt(L))
        worst = {}
        for name, ss in (("two_rates", s), ("halving", 1)):
            worst[name] = max(float(np.mean([ideal(2 ** j, ss, rng) for _ in range(300)]))
                              for j in sorted({1, L // 4, L // 2, (3 * L) // 4, L - 1, L}))
        rows.append((L, s, round(worst["two_rates"], 1), round(worst["halving"], 1)))
        print(*rows[-1])
    # the two-rate network scales with sqrt(log n), halving with log n
    assert all(r[2] <= 12 * math.sqrt(r[0]) for r in rows)
    assert all(r[3] >= 2.5 * r[0] for r in rows)
    assert rows[-1][2] * 2.5 <= rows[-1][3]
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "sqrt_time.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["log2_n", "s", "worst_mean_time_two_rates", "worst_mean_time_halving"])
        w.writerows(rows)
    # Part 2: the network itself, n = 4096, s = 3 (a_2 fires from 512 firing outputs on)
    n, s, steps = 4096, 3, 3000
    g = 2 * math.log((n + 2) * steps / 1e-5)
    for m in (0, 1, 2, 300, 511, 512, 2048, 4096):
        times = []
        for _ in range(100):
            x = np.zeros(n, dtype=bool)
            x[rng.choice(n, m, replace=False)] = True
            y = rng.random(n) < rng.choice([0.0, 0.5, 1.0])
            times.append(network(n, s, x, y, rng.random() < 0.5, rng.random() < 0.5, g, steps, rng))
        assert all(t is not None for t in times), m
        print("network n=4096 m=%d mean time %.1f max %d" % (m, np.mean(times), max(times)))
    print("all asserts passed")


if __name__ == "__main__":
    main()
