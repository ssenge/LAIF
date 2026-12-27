"""Exact checks: (1) balance (2) of README.md on Table 1 of [1] (Thm B.1), K={v,w}; (2) Lemma 2 on random data."""
from fractions import Fraction as F
import random
# (1) x = offset from phi_a, I_k = [k-1,k). A+={e1,b,c}, A0={e2}, G={e3,a}, a: v->w toll 0.
def qc(x): return F(1, 4) * F(1, 3) ** (x.numerator // x.denominator)     # slope of q_c on I_{floor+1}
def dv(x): return qc(x)                                                  # d'_v = d'_w = q'_c
def m2(x):                                                               # x'_{e2}
    if x < 0: return F(1, 3)
    return F(3, 4) if x < 2 else F(0)
def xa(x): return 1 + qc(x)
def xb(x): return 1 - 3 * qc(x)
for i in range(1, 600):
    x = F(i, 97)
    r_w_shift = 1 - qc(x - 1) if x >= 1 else F(1)
    # sum over v,w of the d'-part: in-arc e1 (nu 2) at v, internal b (nu 1, toll 1), out-arc c (nu 2, head t)
    lhs = 2 * dv(x) + dv(x) - (1 - r_w_shift)
    assert lhs == m2(x + 1), (x, lhs, m2(x + 1))                          # b'_K = 0; e2 enters v with toll 1
    assert xa(x) + xb(x + 1) == 2                                         # node w: x'_c(x) = 2 = x'_a(x) + x'_b(x+1)
    if x >= 1: assert xb(x) == r_w_shift                                  # b queued: x'_b(x) = r'_w(x-1)
# (2) random paths carrying a flow y; A+ = saturated arcs, G = others, k in L
random.seed(1); done = 0
for _ in range(20000):
    n = 6; y = {}
    val = 0
    for _ in range(random.randint(1, 4)):
        mid = random.sample(range(1, n - 1), random.randint(0, n - 2)); p = [0] + mid + [n - 1]; a = F(random.randint(1, 5), random.randint(1, 3)); val += a
        for e in zip(p, p[1:]): y[e] = y.get(e, 0) + a
    G = {e for e in y if random.random() < .3}
    c = list(range(n))
    for _ in range(n):
        for u, w in G: c[u] = c[w] = min(c[u], c[w])
    k = [F(random.randint(-9, 9)) for _ in range(n)]; k = [k[c[v]] - k[c[n - 1]] for v in range(n)]
    A = sum(nu * k[w] * (k[w] - k[u]) for (u, w), nu in y.items() if (u, w) not in G) + val * k[0] ** 2
    R = sum(nu * (k[w] - k[u]) ** 2 for (u, w), nu in y.items() if (u, w) not in G) / 2 + val * k[0] ** 2 / 2
    assert A == R; done += any(k)
print('ok', done, 'nonzero k')
