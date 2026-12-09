"""Hill-climb layered instances (positive weights on [0,1]) to many parametric breakpoints, then run transfer.check."""
import random
from fractions import Fraction as Fr
from transfer import check, paths, env_breaks
rng = random.Random(11); eps = Fr(1, 10**12)
k, m = 3, 5; idx = lambda j, i: 1 + j * k + i; n = k * m + 2; t = n - 1
E = [(0, idx(0, i)) for i in range(k)] + [(idx(m - 1, i), t) for i in range(k)] + \
    [(idx(j, i), idx(j + 1, i2)) for j in range(m - 1) for i in range(k) for i2 in range(k)]
P = paths(n, E, 0, t)
def par(W): return env_breaks([(sum(W[e][1] for e in p), sum(W[e][0] for e in p)) for p in P], 0, 1)
def rw():
    c = rng.randint(1, 10**4); return (Fr(c), Fr(rng.randint(-c // 2, 3000)))
best = []
for run in range(3):
    W = {e: rw() for e in E}; cur = par(W)
    for _ in range(1500):
        e = rng.choice(E); old = W[e]; W[e] = rw(); v = par(W)
        if v >= cur: cur = v
        else: W[e] = old
    p_, t_ = check(n, W, 0, t, Fr(0), Fr(1), eps); best.append((p_, t_))
print("ok", best)
