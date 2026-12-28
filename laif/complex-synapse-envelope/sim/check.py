"""Checks for the memory envelope of complex synapses. Time in units of 1/r, SNR divided by sqrt(N)."""
import itertools, math
import numpy as np
from scipy.linalg import expm
from scipy.special import ive

def B(t, p, K=14):
    """E|sum_k c_k (s_k - mu)|, the sum cut after K events (error at most 2 * tail)."""
    c = np.array([math.exp(-t) * t**k / math.factorial(k) for k in range(K)])
    s = np.array(list(itertools.product([1, -1], repeat=K)), dtype=np.int8)
    n = (s == 1).sum(1)
    return (p**n * (1 - p)**(K - n)) @ abs(s @ c - (2 * p - 1) * c.sum()), 2 * (1 - c.sum())

def S(P, D, w, p, t):
    M = len(w); T = p * P + (1 - p) * D
    pi = np.linalg.lstsq(np.vstack([T.T - np.eye(M), np.ones(M)]), np.r_[np.zeros(M), 1], rcond=None)[0]
    return 2 * p * (1 - p) * pi @ (P - D) @ expm(t * (T - np.eye(M))) @ w

beta = lambda t: np.sqrt(ive(0, 2 * t))
rng = np.random.default_rng(1)

# Theorem 1 and 5: random synapses, half of them close to deterministic
for i in range(2000):
    M = rng.integers(2, 8)
    P, D = (rng.dirichlet(np.full(M, .1 if i % 2 else 1.), M) for _ in "PD")
    p, t, w = rng.uniform(.1, .9), rng.choice([.2, .5, 1., 2.]), rng.choice([-1., 1.], M)
    b, tail = B(t, p, 10)
    assert S(P, D, w, p, t) <= b + tail + 1e-9 and b <= beta(t) + 1e-9

# Lemma 2: the window synapse with 2^K states reaches the cut bound
K, t, p = 6, 1.3, .6
st = list(itertools.product([1, -1], repeat=K)); idx = {a: i for i, a in enumerate(st)}
P, D = np.zeros((64, 64)), np.zeros((64, 64))
for a in st:
    P[idx[a], idx[(1,) + a[:-1]]] = D[idx[a], idx[(-1,) + a[:-1]]] = 1
c = np.array([math.exp(-t) * t**k / math.factorial(k) for k in range(K)])
w = np.where(np.array(st) @ c - (2 * p - 1) * c.sum() >= 0, 1., -1.)
assert abs(S(P, D, w, p, t) - B(t, p, K)[0]) < 1e-9

# Theorem 3
two = np.array([[0, 1.], [0, 1.]]), np.array([[1., 0], [1., 0]]), np.array([-1., 1.])
for t in np.linspace(0, math.log(2), 12):
    assert abs(B(t, .5)[0] - math.exp(-t)) < 1e-6 and abs(S(*two, .5, t) - math.exp(-t)) < 1e-9
assert all(B(t, .5)[0] > math.exp(-t) for t in (.75, .8, 1, 2))

# Theorem 4
for t in np.linspace(0, math.log(27 / 16), 8):
    assert all(B(t, p, 12)[0] <= math.exp(-t) + 1e-6 for p in np.linspace(.5, .99, 50))
P3 = np.array([[0, 1., 0], [0, 0, 1], [0, 0, 1]]); D3 = np.array([[1., 0, 0]] * 3); w3 = np.array([-1., -1, 1])
for t in (.3, 11 / 16, 1.):
    assert abs(S(P3, D3, w3, 2 / 3, t) - 16 / 27 * (1 + t) * math.exp(-t)) < 1e-9
assert S(P3, D3, w3, 2 / 3, .69) > math.exp(-.69)

# Corollary 6
for M in list(range(6, 40)) + [100, 1000]:
    t = np.linspace(1e-4, M - 1, 5001); assert (beta(t) < np.exp(-t / (M - 1))).all()
assert beta(4) > math.exp(-1) > beta(5)
for M in (10**4, 10**6):
    t = np.geomspace(M - 1, 100 * M**(4 / 3), 200001); last = t[beta(t) < (M - 1) / (math.e * t)].max()
    print("M", M, "last time below / M^(4/3) constant:", last / ((4 * math.pi)**(1 / 3) * math.exp(-4 / 3) * M**(4 / 3)))
print("all checks passed")
