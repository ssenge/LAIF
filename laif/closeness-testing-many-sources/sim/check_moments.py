"""Exact check (rational arithmetic, full enumeration) for heterogeneous samples: X_t, Y_t ~ p_t independent, t < T.
N_X, N_Y = count vectors, mu = sum p_t, C = sum(diag p_t - p_t p_t^T).
E<N_X,N_Y> = |mu|^2, Var = tr C^2 + 2 mu'C mu, tr C^2 <= |mu|^2, C 1 = 0; flattening: E[1/(1+a_i)] <= 1/mu_i."""
from fractions import Fraction as Q
from itertools import product
import random
random.seed(1)
def dist(k):
    w = [random.choice([0, 0, 1, 2, 5]) for _ in range(k)]
    w[random.randrange(k)] += 1
    return [Q(x, sum(w)) for x in w]
def law(ps, k):
    out = {}
    for xs in product(range(k), repeat=len(ps)):
        pr = Q(1)
        for p, x in zip(ps, xs): pr *= p[x]
        if pr:
            key = tuple(xs.count(i) for i in range(k)); out[key] = out.get(key, 0) + pr
    return out
for trial in range(60):
    k, T = random.choice([2, 3, 4]), random.choice([1, 2, 3, 4])
    ps = [dist(k) for _ in range(T)]
    mu = [sum(p[i] for p in ps) for i in range(k)]
    C = [[sum((p[i] if i == j else 0) - p[i]*p[j] for p in ps) for j in range(k)] for i in range(k)]
    L = law(ps, k); ip = lambda a, b: sum(x*y for x, y in zip(a, b))
    m1 = sum(P*R*ip(a, b) for a, P in L.items() for b, R in L.items())
    m2 = sum(P*R*ip(a, b)**2 for a, P in L.items() for b, R in L.items())
    trC2 = sum(C[i][j]**2 for i in range(k) for j in range(k))
    assert m1 == ip(mu, mu)
    assert m2 - m1**2 == trC2 + 2*sum(mu[i]*C[i][j]*mu[j] for i in range(k) for j in range(k))
    assert trC2 <= ip(mu, mu) and all(sum(r) == 0 for r in C)
    for i in range(k):
        if mu[i]: assert sum(P/Q(1 + a[i]) for a, P in L.items()) <= 1/mu[i]
print("all exact checks passed")
