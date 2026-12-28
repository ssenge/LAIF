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

# Theorem 7: random synapses with at most 7 states, several times
for i in range(1500):
    M = rng.integers(2, 8)
    P, D = (rng.dirichlet(np.full(M, .1 if i % 2 else 1.), M) for _ in "PD")
    p, w = rng.uniform(.1, .9), rng.choice([-1., 1.], M)
    for t in (.5, 3., 20., 100.):
        assert S(P, D, w, p, t) <= math.sqrt(2 * math.log(M) * (1 - math.exp(-t)) / t) + 1e-9

# Theorem 9: random walk
def walk(m):
    P, D = np.zeros((m, m)), np.zeros((m, m))
    for i in range(m):
        P[i, min(i + 1, m - 1)] = D[i, max(i - 1, 0)] = 1
    return P, D, np.where(np.arange(m) < m // 2, -1., 1.)
for t in (1, 5, 20, 100):
    m = 2 * math.ceil(math.sqrt(32 * t)); assert S(*walk(m), .5, t) >= 1 / (2 * m) >= 1 / (4 * math.sqrt(32 * t) + 4)

# Theorem 10: walk with delay line, full chain against S(t) = E A_(K - tau) and against the lower bound
from scipy.stats import nbinom, poisson
def delay_line(t, b):
    L = t / (b + 1); R = 4 * b; h = R / L; m = 2 * math.ceil(4 * math.sqrt(3 * L + 1)); n = m * R * 2**b
    ix = lambda x, f, q: (x * R + f) * 2**b + q      # bits of q: beta_1 is the lowest
    P = [np.zeros((n, n)), np.zeros((n, n))]
    for x in range(m):
        for f in range(R):
            for q in range(2**b):
                for e in (0, 1):
                    y = min(m - 1, max(0, x + 2 * e - 1)); g = (f + 1) % R
                    P[e][ix(x, f, q), ix(y, f, q)] += 1 - h
                    P[e][ix(x, f, q), ix(y, g, (2 * q + (y >= m // 2)) % 2**b if g == 0 else q)] += h
    return P[1], P[0], np.array([2. * (i >> (b - 1) & 1) - 1 for i in range(n)]), m, R, h
for t, b in ((16, 1), (36, 1), (36, 2)):
    P, D, w, m, R, h = delay_line(t, b); n = len(w); T = (P + D) / 2; pi = np.ones(n) / n
    for _ in range(3000): pi = pi @ T
    a, v = [], w
    for k in range(4 * t + 40): a.append(.5 * pi @ (P - D) @ v); v = T @ v
    full = poisson.pmf(np.arange(len(a)), t) @ np.array(a)
    Pw, Dw, vw = walk(m); A, v = [], vw
    for k in range(len(a)): A.append(.5 * np.ones(m) / m @ (Pw - Dw) @ v); v = (Pw + Dw) / 2 @ v
    tau = sum(nbinom.pmf(np.arange(len(a)) + 1 - J, J, h) for J in range((b - 1) * R + 1, b * R + 1)) / R
    exact = sum(poisson.pmf(k, t) * np.dot(tau[:k + 1], A[k::-1]) for k in range(len(a)))
    assert abs(full - exact) < 1e-6 and full >= 1 / (2 * m) >= math.sqrt((b + 1) / t) / 30
    assert n <= 60 * math.sqrt(t) * 2**(1.5 * b)
print("all checks passed")
