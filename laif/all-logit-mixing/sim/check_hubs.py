"""Checks for Theorem 6 in PROOFS.md: hubs joined by paths with l edges, M triangles on each hub. One core, about a minute."""
import itertools, math, random
import numpy as np

def choose(beta):
    """smallest odd l and then smallest M with R < 1"""
    t = math.tanh(beta / 2)
    for l in range(1, 2001, 2):
        th = t**l; d = math.ceil(1 / th) - 1
        if d < 3: continue
        assert d * th < 1
        g = math.atanh(th) * (d - 2 * math.sqrt(d - 1) - 1)
        if g > math.log(2) + 1e-6: break
    else: raise ValueError
    M = 1
    while 2 * (1 + math.exp(-4 * M * math.atanh(t**3))) * math.exp(-g) >= 1: M += 1
    return l, d, M, 2 * (1 + math.exp(-4 * M * math.atanh(t**3))) * math.exp(-g)

for beta in (.2, .5, 1, 2, 4, 6):
    l, d, M, R = choose(beta); assert R < 1
    print(f"beta {beta}: l {l}, d {d}, M {M}, D {d + 2*M}, R {R:.4f}, d*theta {d * math.tanh(beta/2)**l:.4f}")

def ising_sum(E, n, beta, fixed):
    """sum of exp(beta/2 sum s_u s_v) over the free spins"""
    free = [v for v in range(n) if v not in fixed]; tot = 0.
    for c in itertools.product((-1, 1), repeat=len(free)):
        s = dict(fixed); s.update(zip(free, c)); tot += math.exp(beta / 2 * sum(s[u] * s[v] for u, v in E))
    return tot

# hub weights by brute force: two hubs 0,1, a path with 3 edges between them, one triangle on hub 0
for beta in (.7, 1.5):
    t = math.tanh(beta / 2); K = math.atanh(t**3); J = 2 * math.atanh(t**3)
    E = [(0, 2), (2, 3), (3, 1), (0, 4), (0, 5), (4, 5)]; n = 6
    g = {h: ising_sum(E, n, beta, {0: h[0], 1: h[1]}) for h in itertools.product((-1, 1), repeat=2)}
    for h in g: assert abs(g[h] / g[1, 1] - math.exp(K * (h[0] * h[1] - 1))) < 1e-10        # triangle invisible in G
    C = [(u, v + n) for u, v in E] + [(v, u + n) for u, v in E]
    w = {h: ising_sum(C, 2 * n, beta, {0: h[0], 1: h[1], n: h[2], n + 1: h[3]}) for h in itertools.product((-1, 1), repeat=4)}
    W = lambda a, b, a1, b1: math.exp(J * a * a1 + K * (a * b1 + b * a1))
    for h in w: assert abs(w[h] / w[1, 1, 1, 1] - W(*h) / W(1, 1, 1, 1)) < 1e-10

# inequality (2) by enumeration, with the true eigenvalue bound of H
for N, E in ((4, list(itertools.combinations(range(4), 2))), (5, [(i, (i + 1) % 5) for i in range(5)]), (6, list(itertools.combinations(range(6), 2)))):
    A = np.zeros((N, N))
    for u, v in E: A[u, v] = A[v, u] = 1
    d = A[0].sum(); lam = np.sort(np.abs(np.linalg.eigvalsh(A)))[-2]; X = np.array(list(itertools.product((-1, 1), repeat=N)), float)
    for J in (.3, 1., 2.):
        for K in (.1, .3, .8):
            W = np.exp(J * X @ X.T + K * X @ A @ X.T); m = X.sum(1)
            assert W[np.outer(m, m) <= 0].sum() / W.sum() <= (2 * (1 + math.exp(-2 * J)) * math.exp(-K * (d - lam)))**N * (1 + 1e-9)

# illustration, not used in the proof: heat bath on the hub systems for a random 40-regular H, started from all plus
rng = np.random.default_rng(1); N, d = 300, 40
while True:
    st = rng.permutation(np.repeat(np.arange(N), d)).reshape(-1, 2); A = np.zeros((N, N))
    np.add.at(A, (st[:, 0], st[:, 1]), 1); np.add.at(A, (st[:, 1], st[:, 0]), 1); break
K, J = math.atanh(.95 / d), 2.
s = np.ones(N); x = np.ones(N); y = np.ones(N); a = []; b = []
for sweep in range(400):
    for u in rng.integers(0, N, N): s[u] = 1 if rng.random() < 1 / (1 + math.exp(-2 * K * (A[u] @ s))) else -1
    x = np.where(rng.random(N) < 1 / (1 + np.exp(-2 * (K * A @ y + J * y))), 1., -1.)
    y = np.where(rng.random(N) < 1 / (1 + np.exp(-2 * (K * A @ x + J * x))), 1., -1.)
    if sweep >= 200: a.append(s.mean()); b.append((x.mean() + y.mean()) / 2)
print(f"hub magnetization from all plus, second half: one-logit {np.mean(a):.3f}, all-logit {np.mean(b):.3f} (min {min(b):.3f})")
print("all checks passed")
