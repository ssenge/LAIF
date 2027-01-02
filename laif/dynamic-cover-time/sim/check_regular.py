"""Small exact checks of the construction and constants in proofs/REGULAR.md (toy leg lengths, not asymptotics)."""
import math, random
import numpy as np
random.seed(1)

def complete(s, f, d):                       # Lemma 1: heap tree + switching, vertices 0..s-1
    adj = [set() for _ in range(s)]; F = set()
    def add(u, v): adj[u].add(v); adj[v].add(u)
    for i in range(2, s + 1): add(i - 1, i // 2 - 1)
    while True:
        de = [u for u in range(s) if len(adj[u]) < f[u]]
        if not de: return adj
        u = de[0]; w = [v for v in de[1:] if v not in adj[u]]
        if w: add(u, w[0]); F.add((u, w[0])); continue
        v = de[1] if len(de) > 1 else u
        assert v != u or f[u] - len(adj[u]) >= 2
        bad = adj[u] | adj[v] | {u, v}
        a, b = random.choice([e for e in sorted(F) if not bad & set(e)])
        F.remove((a, b)); adj[a].remove(b); adj[b].remove(a)
        add(u, a); add(v, b); F |= {(u, a), (v, b)}

def build(d, b, sizes, ells):
    E = []; n = 0
    def piece(s, low):
        nonlocal n
        f = [d] * s
        for v, k in low.items(): f[v] = d - k
        adj = complete(s, f, d); o = n; n += s
        E.extend((o + u, o + v) for u in range(s) for v in adj[u] if u < v)
        return o
    m = len(sizes)
    o = piece(b, {b - 1 - i: 2 for i in range(m)}); legs = []
    for i in range(m):
        w = a = o + b - 1 - i; blocks = []
        for _ in range(ells[i]):
            V = list(range(n, n + d + 1)); n += d + 1; W, x, y = V[:3]
            E.extend((p, q) for p in V for q in V if p < q and (p, q) not in ((W, x), (W, y)))
            E.extend([(w, x), (w, y)]); w = W; blocks.append(V)
        s = sizes[i]; p = piece(s, {s - 1: 1, s - 2: 1})
        E.extend([(w, p + s - 1), (w, p + s - 2)])
        legs.append((a, w, blocks, range(p, p + s)))
    return n, E, legs

for d in (3, 4, 5, 6):
    b, sizes, ells = 120, [60, 40], [7, 5]
    n, E, legs = build(d, b, sizes, ells)
    assert len({frozenset(e) for e in E}) == len(E)
    A = np.zeros((n, n))
    for u, v in E: A[u, v] = A[v, u] = 1
    assert (A.sum(0) == d).all()
    Lap = np.diag(A.sum(0)) - A
    assert np.linalg.eigvalsh(Lap)[1] > 1e-9                       # connected
    G = np.linalg.pinv(Lap); g = np.diag(G); R = g[:, None] + g[None] - 2 * G
    rho = .5 + 1.5 / (d - 2); P = np.eye(n) / 2 + A / (2 * d)
    for i, (a, c, blocks, D) in enumerate(legs):
        assert abs(R[0, c] - R[0, a] - rho * ells[i]) < 1e-8
        keep = [v for v in range(n) if v not in (0, c)]
        u = np.zeros(n); u[c] = 1
        u[keep] = np.linalg.solve(np.eye(n - 2) - P[np.ix_(keep, keep)], P[keep, c])
        assert abs(P[0] @ u - 1 / (2 * d * R[0, c])) < 1e-9          # F1
        assert (u[keep] <= R[keep, 0] / R[c, 0] + 1e-9).all()       # F3
        for j, V in enumerate(blocks, 1):
            assert R[V[0], V].max() <= 2
            assert (R[0, V] >= rho * (j - 1)).all()
    Gr = np.linalg.inv(np.eye(n - 1) - P[1:, 1:])
    assert (Gr.max(0) <= 2 * d * R[0, 1:] + 1e-6).all()             # F4
    assert (Gr.sum(1) <= 2 * d * n * R[0, 1:] + 1e-6).all()         # F2

# constants
assert 2 * sum(j ** (-3 / math.log(2)) for j in range(2, 10**5)) < .17
assert all(1 - q >= 4 ** -q - 1e-12 for q in np.linspace(0, .5, 1001))
assert 2200 / (96 * math.sqrt(128)) >= 2 and 9 * math.log(32) <= 32
# (1) and the fourth moment
p = np.array([1.0])
for t in range(1, 400):
    p = np.convolve(p, [.25, .5, .25]); x = np.arange(-t, t + 1)
    assert abs(p @ x**4 - (t / 2 + .75 * t * (t - 1))) < 1e-6 * t * t
    assert p[np.abs(x) >= math.sqrt(t) / 2].sum() >= 1 / 16
print("all checks passed")
