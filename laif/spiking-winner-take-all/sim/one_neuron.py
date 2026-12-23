"""One inhibitor with a history period of two steps solves winner-take-all (ONE_NEURON.md).

Exact part: transition table, success probability and expected time of the error-free chain.
Random part: the full network with the sigmoid from random initial states."""
from fractions import Fraction as F
from math import comb
import numpy as np


def pot_y(x, y, a1, a2):  # in units of gamma; a1, a2: inhibitor one and two steps ago
    return 5 * x + 3 * y - 2 * a1 - 2 * a2 - 4


def pot_a(k, a1):
    return F(2 * k - 2 * a1 - 1, 2)


# margins and transition table of Section 2
for a1 in (0, 1):
    for a2 in (0, 1):
        s = a1 + a2
        assert all(pot_y(0, y, a1, a2) <= -1 for y in (0, 1))
        assert (pot_y(1, 0, a1, a2) >= 1) == (s == 0) and pot_y(1, 0, a1, a2) != 0
        assert pot_y(1, 1, a1, a2) == 4 - 2 * s
    for k in range(50):
        assert abs(pot_a(k, a1)) >= F(1, 2)
        assert (pot_a(k, a1) > 0) == (k >= 2 or (k == 1 and a1 == 0))


def step(k, a1, a2, m):  # law of (k', a1', a2') without gate errors, k <= m firing outputs with firing input
    a = int(pot_a(k, a1) > 0)
    s = a1 + a2
    if s == 0:
        return {(m, a, a1): F(1)}
    if s == 1:
        return {(k, a, a1): F(1)}
    return {(j, a, a1): F(comb(k, j), 2 ** k) for j in range(k + 1)}


# from every state a valid stable state is reached; Lemma 2 (at least 2/3)
for m in range(1, 9):
    good = {(1, 0, 1), (1, 1, 0)}
    for g in good:
        assert set(step(*g, m)) <= good
    states = [(k, a, b) for k in range(m + 1) for a in (0, 1) for b in (0, 1)]
    reach = set(good)
    while True:
        new = {q for q in states if q not in reach and any(r in reach for r in step(*q, m))}
        if not new:
            break
        reach |= new
    assert reach == set(states)
p = [F(0), F(1)]
for k in range(2, 120):
    p.append(sum(comb(k, j) * p[j] for j in range(1, k)) / (2 ** k - 1))
    assert p[k] >= F(2, 3)
print("transition table, stable states and Lemma 2 (k < 120): agree")


def run(rng, n, m, gamma, ts, limit=10 ** 5):
    """First time after which the outputs are valid and unchanged for ts steps."""
    x = np.zeros(n, int)
    x[rng.choice(n, m, replace=False)] = 1
    y = rng.integers(0, 2, n)
    a1, a2 = rng.integers(0, 2, 2)
    start = None
    for t in range(limit):
        ok = y.sum() == min(1, m) and (y <= x).all()
        if not ok:
            start = None
        elif start is None or (y != old).any():
            start = t
        if start is not None and t - start >= ts:
            return start
        old = y
        prob_y = 1 / (1 + np.exp(-gamma * pot_y(x, y, a1, a2)))
        prob_a = 1 / (1 + np.exp(-gamma * float(pot_a(int(y.sum()), a1))))
        y, a1, a2 = (rng.random(n) < prob_y).astype(int), int(rng.random() < prob_a), a1
    return None


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    print("n, firing inputs, runs, runs without a stable winner, mean time, largest time")
    for n in (4, 16, 64, 256, 1024, 4096):
        for m in sorted({0, 1, 2, n // 2, n}):
            t = [run(rng, n, m, 60.0, 200) for _ in range(300)]
            done = [v for v in t if v is not None]
            print(n, m, len(t), len(t) - len(done), "%.1f" % np.mean(done), max(done))
