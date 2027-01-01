"""Checks for proofs/PROOFS.md. Exact algebra, the pathwise comparison of Theorem B, the game identity, parameters of Theorem A, small simulations."""
import math, random
import numpy as np
rng = random.Random(1)

def mean(vals, p):
    a, b = min(vals), max(vals)
    if p == math.inf or b - a < 1e-14: return (a + b) / 2
    lo, hi = a, b
    for _ in range(45):
        x = (lo + hi) / 2
        s = sum(math.copysign(abs(v - x) ** (p - 1), v - x) for v in vals)
        lo, hi = (x, hi) if s > 0 else (lo, x)
    return (lo + hi) / 2

def tree(m, K):
    nb, dep, layer = [[]], [0], [0]
    for d in range(1, K + 1):
        new = []
        for u in layer:
            for _ in range(m):
                v = len(nb); nb.append([u]); nb[u].append(v); dep.append(d); new.append(v)
        layer = new
    return nb, dep

def rand_graph(n):
    nb = [set() for _ in range(n)]
    hub = rng.random() < .5
    for v in range(1, n):
        u = 0 if hub and rng.random() < .6 else rng.randrange(v)
        nb[u].add(v); nb[v].add(u)
    for _ in range(rng.randrange(n)):
        u, v = rng.sample(range(n), 2); nb[u].add(v); nb[v].add(u)
    return [sorted(s) for s in nb]

def psi(nb, f, p): return max(abs(mean([f[v] for v in nb[u]], p) - f[u]) for u in range(len(nb)))

def tau(nb, f0, p, eps, every=1):
    f = list(f0); n = len(f); t = 0
    while max(f) - min(f) > eps:
        for _ in range(every):
            u = rng.randrange(n); f[u] = mean([f[v] for v in nb[u]], p)
        t += every
    return t

h = lambda i, K: (1 - math.cos(math.pi * i / K)) / 2
INF = math.inf

# 1. Profile of Theorem A: psi = (1-cos(pi/K))/2 exactly, R = 1.
for m, K in [(2, 7), (3, 5), (12, 3)]:
    nb, dep = tree(m, K); f = [h(d, K) for d in dep]
    assert abs(psi(nb, f, INF) - (1 - math.cos(math.pi / K)) / 2) < 1e-12
    assert psi(nb, f, INF) <= math.pi ** 2 / (4 * K * K)

# 2. Theorem B: f0 - psi N^- <= f_t <= f0 + psi N^+ pathwise, and E N <= e sqrt(Delta) t.
for _ in range(300):
    n = rng.randrange(3, 25); nb = rand_graph(n); f0 = [rng.random() for _ in range(n)]
    q = psi(nb, f0, INF); f = f0[:]; Np = [0.] * n; Nm = [0.] * n
    for _ in range(6 * n):
        u = rng.randrange(n); N = nb[u]
        wl = min(N, key=f0.__getitem__); wh = max(N, key=f0.__getitem__)
        Np[u] = 1 + (max(Np[v] for v in N) + Np[wl]) / 2
        Nm[u] = 1 + (max(Nm[v] for v in N) + Nm[wh]) / 2
        f[u] = mean([f[v] for v in N], INF)
        assert all(f0[x] - q * Nm[x] - 1e-9 <= f[x] <= f0[x] + q * Np[x] + 1e-9 for x in range(n))

# 3. Game bound: any choice rule for the maximizer gives a lower bound for f_T.
for _ in range(100):
    nb, dep = tree(3, 3); n = len(nb); f0 = [h(d, 3) for d in dep]
    U = [rng.randrange(n) for _ in range(5 * n)]; f = f0[:]; hist = [f0[:]]
    for u in U: f[u] = mean([f[v] for v in nb[u]], INF); hist.append(f[:])
    def game(y, s):
        while s and U[s - 1] != y: s -= 1
        if not s: return f0[y]
        g = hist[s - 1]; c = nb[y][(7 * s) % len(nb[y])]; w = min(nb[y], key=g.__getitem__)
        return (game(c, s - 1) + game(w, s - 1)) / 2
    x = rng.randrange(n); assert game(x, 40) <= hist[40][x] + 1e-9

# 4. Parameters of Theorem A (L = log m), all error terms; asymptotic, so L is huge.
print("log10 L |   k   | E time/T | fall prob | ratio bound")
last = 9
for e in (16, 20, 24, 30, 40):
    L = 10. ** e; K = L * L; k = math.floor(1e-4 * math.sqrt(L) / math.log(L) ** 1.5); assert k >= 1
    T = 100 * K * K / k; g = 4 * math.log(T); B = math.ceil(1e4 * g * g * k); a = 8 * L; J = T / B + 1
    assert k * B * math.log(2 * k) <= L / 4            # P(F) >= m^(-1/4)
    assert (2 * T / g + 1) * math.exp(-g / 2) <= .5    # P(G) >= 1/2
    time = 2 * K * K / k + g * (J + 4 * K * math.sqrt(J) + K + 1) + g * (4 * K + 1) + a * (1.5 * K + 1)
    U = T / (L / 4) + 1; fall = ((.03 * K) ** 2 + 4 * U + 1) / (.2 * K) ** 2
    assert time / T <= .05 and fall <= .05
    low = .95 * .95 * h(.8, 1); assert 1 - low < .25
    r = 100 * math.pi ** 2 / 4 / k; assert r < last; last = r
    print(f"{e:7d} | {k:.2e} | {time/T:.4f} | {fall:.4f} | {r:.2e}")

# 5. Small simulations: Etau psi/(nR), eps = R/2. Illustration only.
print("tree m K p ratio")
for m, K, reps in [(2, 4, 40), (5, 3, 20), (12, 2, 20), (40, 2, 5)]:
    nb, dep = tree(m, K); f = [h(d, K) for d in dep]
    for p in (INF, 3, 1.5):
        q = psi(nb, f, p); r = np.mean([tau(nb, f, p, .5, max(1, len(nb) // 20)) for _ in range(reps if p == INF else 4)]) * q / len(nb)
        assert p != INF or r >= 1 / (16 * math.e * math.sqrt(m + 1)); print(m, K, p, round(float(r), 3))

def layered(sizes):
    idx, c = [], 0
    for s in sizes: idx.append(range(c, c + s)); c += s
    nb = [[] for _ in range(c)]
    for A, C in zip(idx, idx[1:]):
        for u in A:
            for v in C: nb[u].append(v); nb[v].append(u)
    K = len(sizes) - 1
    return nb, [h(i, K) for i, A in enumerate(idx) for _ in A]
print("layers 1,m,1,m,1,m,1: m p ratio")
for m in (1, 4, 16, 64):
    nb, f = layered([1, m, 1, m, 1, m, 1])
    for p in (INF, 3, 1.5): print(m, p, round(float(np.mean([tau(nb, f, p, .5) for _ in range(150 if p == INF else 12)])) * psi(nb, f, p) / len(nb), 3))

print("random search, n<=8: p, smallest ratio found")
for p in (INF, 3, 1.5):
    best = 9
    for _ in range(250 if p == INF else 80):
        nb = rand_graph(rng.randrange(3, 9)); f = [rng.random() for _ in nb]; R = max(f) - min(f)
        best = min(best, np.mean([tau(nb, f, p, R / 2) for _ in range(25)]) * psi(nb, f, p) / (len(nb) * R))
    print(p, round(float(best), 3))
print("all asserts passed")
