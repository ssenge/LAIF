"""Closure learner against i.i.d. points with labels chosen by nature (replay setting).

d disjoint threshold chains on (0,1], target f* = 1 everywhere, D uniform.
State per chain: m = smallest point revealed as true, prediction 1{x >= m}; the first hypothesis is 0.
Truthful nature: always reveal 1.  Selective nature: if x < m and m - x > eps (a step of order sqrt(d/T)), show the replayed
label 0 of the first hypothesis (legal in every round t >= 2), otherwise reveal 1.
A mistake is counted only when the true label is shown and differs from the prediction.
"""
import math
import numpy as np


def play(T, d, selective, rng):
    m = [1.0] * d
    eps = [math.sqrt(2 * d / T) if selective else 2.0] * d  # best constant step on a unit interval
    mistakes = 0
    for t, (c, x) in enumerate(zip(rng.integers(d, size=T).tolist(), rng.random(T).tolist())):
        if x < m[c]:                       # current prediction 0, truth 1
            if m[c] - x <= eps[c] or t == 0:  # round 1 has no earlier hypothesis, so truth is forced
                mistakes += 1
                m[c] = x
                if t == 0 and selective:
                    eps[c] = math.sqrt(2 * d * x / T)  # retune to the remaining length
            # else: label 0 = first hypothesis at x, a legal replay, no mistake, no update
    return mistakes


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    print("d T truthful selective sqrt(2dT) d*(1+ln(T/d))")
    for d in (1, 4, 16):
        for T in (1_000, 10_000, 100_000):
            reps = 40
            tr = [play(T, d, False, rng) for _ in range(reps)]
            se = [play(T, d, True, rng) for _ in range(reps)]
            a, b = np.mean(tr), np.mean(se)
            print(d, T, round(a, 1), round(b, 1), round(math.sqrt(2 * d * T), 1), round(d * (1 + math.log(T / d)), 1))
            assert a <= d * (1 + math.log(T / d)) * 1.25          # leave-one-out bound, truthful
            assert b >= 0.5 * math.sqrt(2 * d * T)                 # selective replay is of order sqrt(dT)
            assert max(se) <= math.e * math.sqrt(d * T) * 1.05     # first-moment upper bound e*sqrt(dT)
    print("ok")
