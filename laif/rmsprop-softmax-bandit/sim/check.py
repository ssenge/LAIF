"""Checks for README.md: Theorem 1 on random instances (floating point), Theorem 4 in interval arithmetic."""
import numpy as np
from mpmath import iv

rng = np.random.default_rng(0)
for _ in range(300):
    K = int(rng.integers(2, 7)); r = rng.random(K)
    if rng.random() < .3: r[rng.integers(K)] = r.max()
    eta = 10 ** rng.uniform(-2, 1); beta = rng.choice([0, .5, .9, .99])
    gap = r.max() - r; best = gap == 0
    if best.all(): continue
    th = rng.normal(size=K) * rng.choice([0, 1]); v = np.zeros(K); lam = f1 = fo = None; Po = 0
    for t in range(200):
        p = np.exp(th - th.max()); p /= p.sum(); f = p @ gap; P = p[best].sum()
        if t == 0: f1 = f; lam = max(1 - P * (1 - np.exp(-eta / 3)), np.sqrt((1 + beta) / 2)); fo = f
        if f < 1e-12: break
        assert f <= fo * (1 + 1e-9) and P >= Po - 1e-9 and f <= f1 * lam ** t * (1 + 1e-9)
        fo, Po = f, P
        g = p * (gap - f); v = beta * v + (1 - beta) * g * g
        th = th - eta * np.divide(g, np.sqrt(v), out=np.zeros(K), where=v > 0)
print("Theorem 1: random instances pass")

iv.dps = 800
gap = [iv.mpf(n) / 100 for n in (0, 8, 17, 45)]
b1, b2 = iv.mpf(99) / 100, iv.mpf(999) / 1000
th = [iv.mpf(0)] * 4; v = [iv.mpf(0)] * 4; m = fo = None
for t in range(1, 601):
    e = [iv.exp(x) for x in th]; Z = sum(e); p = [x / Z for x in e]
    f = sum(a * b for a, b in zip(p, gap))
    if t == 3: assert p[0].b < (iv.mpf(907) / 100000).a
    if t >= 10: assert p[0].b < (iv.mpf(2) / 10**16).a and f.a > (iv.mpf(799) / 10000).b and f.b < gap[1].a
    if t >= 5: assert f.a > fo.b            # f_t > f_{t-1}
    fo = f
    g = [a * (d - f) for a, d in zip(p, gap)]
    m = g if m is None else [b1 * x + (1 - b1) * y for x, y in zip(m, g)]
    v = [b2 * x + (1 - b2) * y ** 2 for x, y in zip(v, g)]
    assert all(x.a > 0 for x in v)
    th = [x - y / iv.sqrt(z) for x, y, z in zip(th, m, v)]
print("Theorem 4: all inequalities hold for t <= 600")
