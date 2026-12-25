"""Lower-bound nature with a target fixed before the game, against several learners.

Points 0..n-1, targets {0..k}.  Points 0 and n-1 are anchors (mass 1/4 each), the rest is uniform.
Nature climbs through the zero set Z of the first hypothesis; the target is all but the last point,
or it ends at / just before a uniformly chosen p, where nature exploits a premature prediction 1.
By symmetry only first hypotheses with at least half zeros are used (the other case is mirrored).
Every shown label is checked to be the truth or the label of an earlier hypothesis.
"""
import math
import numpy as np


class Closure:                      # largest revealed positive
    def __init__(s, n, rng): s.n, s.m, s.rng = n, 0, rng
    def pred(s, x): return int(x < s.m)
    def see(s, x, y):
        if y and not s.pred(x): s.m = x + 1

class Overshoot(Closure):           # one third of the way from the evidence to the end
    def pred(s, x): return int(x < s.m + (s.n - s.m) // 3) if s.m else 0

class Coin(Closure):                # fresh random threshold above the evidence, as a function of the round
    c = 0
    def pred(s, x): return int(x < s.m + s.c) if s.m else 0
    def see(s, x, y):
        super().see(x, y); s.c = int(s.rng.integers(0, max(1, s.n - s.m)))

class Last:                         # last shown label per point
    def __init__(s, n, rng): s.h = [0] * n
    def pred(s, x): return s.h[x]
    def see(s, x, y): s.h[x] = y

class Majority:
    def __init__(s, n, rng): s.c = [0] * n
    def pred(s, x): return int(s.c[x] > 0)
    def see(s, x, y): s.c[x] += 1 if y else -1


def game(L, n, T, rng):
    learner = L(n, rng)
    h1 = [learner.pred(x) for x in range(n)]
    Z = [x for x in range(1, n - 1) if h1[x] == 0]
    assert len(Z) >= (n - 2) / 2
    p = None
    k = n - 2                                    # target {0..k}
    if rng.random() < .5:
        p = Z[rng.integers(len(Z))]; k = p - int(rng.random() < .5)
    shown = [set() for _ in range(n)]            # labels predicted so far on each point
    q = np.full(n, .5 / (n - 2)); q[0] = q[-1] = .25
    i, trapped, mistakes = 0, False, 0
    for t, x in enumerate(rng.choice(n, size=T, p=q).tolist()):
        pred = [learner.pred(z) for z in range(n)]
        truth = int(x <= k)
        if t == 0 or x in (0, n - 1):
            y = truth
        elif h1[x]:
            y = 1
        elif i == len(Z) or x < Z[i]:
            y = truth                            # already revealed
        elif x > Z[i]:
            y = 0
        elif x != p:
            y = truth; i += y                    # past the end of the target only truth is shown
        elif trapped:
            y = 1 - pred[x]
        elif pred[x]:
            y = 0; trapped = True
        else:
            y = truth; i += y                    # a mistake if the target contains p
        assert y == truth or y in shown[x], "illegal label"
        mistakes += y == truth and y != pred[x]
        for z in range(n): shown[z].add(pred[z])
        learner.see(x, y)
    return mistakes


if __name__ == "__main__":
    rng = np.random.default_rng(5)
    for n in (16, 32):
        for L in (Closure, Overshoot, Coin, Last, Majority):
            ms = [game(L, n, n * n, rng) for _ in range(150 if n == 16 else 60)]
            print(L.__name__, "n", n, "T", n * n, "mean", round(float(np.mean(ms)), 2), "mean/n", round(float(np.mean(ms)) / n, 3))
            assert np.mean(ms) >= n / 32
    print("ok")
