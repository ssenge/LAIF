"""Numerical check of the constants in Lemma 5 and of the bounds (4) and (5) in PROOF.md, over many states (p, D)."""
import random
from math import exp, log, sqrt, lgamma
import numpy as np
from check import stats
rng = random.Random(1)
def states(k):
    for _ in range(k):
        D = {}
        for _ in range(rng.randint(1, 4)): D[int(2 * 10 ** rng.uniform(0, 2.7))] = int(10 ** rng.uniform(0, 3))
        D = {max(c, 2): d for c, d in D.items()}
        yield max(2, int(2 * 10 ** rng.uniform(0, 3.3))), D
def tau(p, D):
    M = p + sum(c * d for c, d in D.items())
    return M, p / M + sum(c * d / M * min(1, c / p) for c, d in D.items())
one = 0
for p, D in states(40000):                                  # (i), one step: E exp(-l(x-1)) <= 1 + 9 l^2 rho
    M, t = tau(p, D); rho = p * t
    assert t <= 1 + 1e-12 and t >= p / M - 1e-15 and t >= 1 / (2 * p) - 1e-15
    for l in (1 / p, p ** -.5, rng.uniform(1 / p, 1), 1):
        m = (M - 1 - sum(D.values())) * exp(l) + sum(d * exp(-l * (c - 1)) for c, d in D.items())
        one = max(one, (m / (M - 1) - 1) / (l * l * rho))
assert one <= 9
K = 1 + sum(2 ** (i + 1) for i in range(5)) + sum(2 ** (i + 1) * exp(-2 ** i / 36) for i in range(60))
worst = tail = 0
for _ in range(400):                                        # exact law of T for one degree c, uniform arrangement and forest
    c = rng.choice((2, 2, 3, 5, 10, 40)); d = rng.randint(1, 1500 // c); p = rng.randint(3, 400); D = {c: d}
    M, t = tau(p, D); rho = p * t; L = M - d; j = rng.randint(1, p - 2)
    lb = lambda n, k: lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
    E = F = cum = 0; cdf = []
    for a in range(d + 1):                                  # T = j + c a
        s = j + c * a; R = M - 1 - s
        if R < d - a: break
        q = exp(lb(s, a) + lb(R, d - a) - lb(M - 1, d)) * j / s
        E += q / s; cum += q; cdf.append((s, cum))
        if R: F += q * (p - 1 - j) * (M - 1) / ((p - 1) * R) / (1 + s - a)
    bound = K + 8 * j * exp(-j / 2)
    worst = max(worst, E * j * j / rho / bound); assert E <= bound * rho / j ** 2
    assert F <= max(4 * bound, 8) * rho / j ** 2 + 1e-12    # Lemma 5 for the forest: 1/(1+L_j) <= 2/T, factor 2, or the range s > (M-1)/2
    for s, q in cdf:                                        # (ii) with the best admissible l
        l = min(1, max(1 / p, j / (18 * s * rho))); b = exp(min(0, -l * j + 9 * s * l * l * rho))
        assert q <= b * (1 + 1e-9); tail = max(tail, q / b)
R = np.array([stats(p, D) for p, D in [(p, {2: m, A: k}) for p in (2, 3, 7, 30) for m in (1, 30, 300) for A in (3, 9, 60, 500) for k in (1, 4)]])
print("largest (E exp(-l(x-1)) - 1)/(l^2 rho): %.3f (constant 9)" % one)
print("E[1/T] j^2/rho: at most %.3f of the constant of the proof; tail bound (ii): at most %.3f of it" % (worst, tail))
print("g sqrt(p/tau) <= %.3f, kappa sqrt(p)/tau >= %.3f, g/(kappa M^(1/4)) <= %.3f on %d states" % (R[:, 0].max(), R[:, 1].min(), R[:, 2].max(), len(R)))
