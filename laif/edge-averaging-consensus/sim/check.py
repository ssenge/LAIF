"""Checks for proofs/PROOFS.md: inequality (1.1), Theorem 1 on small graphs with exact L(r), and the decay of q_t on grids."""
import itertools, math
import numpy as np
rng = np.random.default_rng(5)
KAPPA = (1 - math.exp(-1)) / 4

def cycle(n): return [(i, (i + 1) % n) for i in range(n)]
def path(n): return [(i, i + 1) for i in range(n - 1)]
def complete(n): return list(itertools.combinations(range(n), 2))
def torus(m, d):
    idx = np.arange(m ** d).reshape((m,) * d)
    return [e for a in range(d) for e in zip(idx.ravel().tolist(), np.roll(idx, -1, a).ravel().tolist())]

def dirichlet(E, n):
    """L(r) for r = 0..n (L[0] unused): smallest eigenvalue of principal submatrices of the Laplacian; supersets have smaller values."""
    A = np.zeros((n, n))
    for x, y in E: A[x, x] += 1; A[y, y] += 1; A[x, y] -= 1; A[y, x] -= 1
    L = [math.inf]
    for r in range(1, n + 1):
        L.append(max(0., min(np.linalg.eigvalsh(A[np.ix_(S, S)])[0] for S in map(list, itertools.combinations(range(n), r)))) if r < n else 0.)
    return L

def phi(q, L, n):
    """integral of ds/(s L(4/s)) over [q,1]; L(4/s) is constant between the points 4/k"""
    if 4 / q >= n: return math.inf
    pts = sorted({q, 1.} | {4 / k for k in range(5, n + 1) if q < 4 / k < 1})
    return sum(math.log(b / a) / L[math.floor(4 / ((a + b) / 2))] for a, b in zip(pts, pts[1:]))

def step(w, q, e):
    x, y = e; s = w[x] - w[y]; w[x] = w[y] = (w[x] + w[y]) / 2
    return q - s * s / 2

# (1.1) and Theorem 1 with exact L(r)
for name, E, n in (("cycle 12", cycle(12), 12), ("path 11", path(11), 11), ("grid 3x4", [(4*i+j, 4*i+j+1) for i in range(3) for j in range(3)] + [(4*i+j, 4*i+j+4) for i in range(2) for j in range(4)], 12), ("complete 9", complete(9), 9)):
    L = dirichlet(E, n); assert all(a >= b - 1e-12 for a, b in zip(L[1:], L[2:])) and all(L[r] >= 1 / r**2 for r in range(1, n))
    for _ in range(3000):
        w = rng.dirichlet(np.full(n, rng.choice([.05, .3, 1.]))); q = float(w @ w)
        if 4 / q < n: assert sum((w[x] - w[y])**2 / 2 for x, y in E) >= q * L[math.floor(4 / q)] / 4 - 1e-12
    ts = np.array([.5, 1, 2, 4]); vals = np.zeros((3000, len(ts)))
    for k in range(len(vals)):
        w = [0.] * n; w[0] = 1.; q = 1.; t0 = 0.
        for j, t in enumerate(ts):
            for e in rng.integers(0, len(E), rng.poisson(len(E) * (t - t0))): q = step(w, q, E[e])
            t0 = t; vals[k, j] = math.exp(-phi(q, L, n))
    m = vals.mean(0); assert (m <= np.exp(-KAPPA * ts) + 1e-12).all()
    print(f"{name:11s} E exp(-Phi) at t = .5,1,2,4:", m.round(4), " bound", np.exp(-KAPPA * ts).round(3))

# decay of q_t on grids: q_t t^(d/2), mean and largest of the runs
print("grids: t^(d/2) q_t at t = 1, 2, 4, 8 (mean | largest of 100 runs)")
for m, d in ((101, 1), (24, 2), (12, 3)):
    E = torus(m, d); ts = [1, 2, 4, 8]; Q = []
    for _ in range(100):
        w = [0.] * m**d; w[0] = 1.; q = 1.; t0 = 0; row = []
        for t in ts:
            for e in rng.integers(0, len(E), rng.poisson(len(E) * (t - t0))).tolist():
                x, y = E[e]
                if w[x] != w[y]: q = step(w, q, E[e])
            t0 = t; row.append(q * t ** (d / 2))
        Q.append(row)
    Q = np.array(Q); print(" d =", d, Q.mean(0).round(3), "|", Q.max(0).round(3))

# consensus times on two-dimensional tori
print("two-dimensional tori, uniform +-1 opinions, eps = 0.5: mean of tau/ln n over 5 runs")
for m in (8, 16, 32, 64):
    E = torus(m, 2); n = m * m; out = []
    for _ in range(5):
        f = rng.choice([-1., 1.], n).tolist(); t = 0.
        while max(f) - min(f) > .5:
            for e in rng.integers(0, len(E), rng.poisson(len(E) * .1)).tolist():
                x, y = E[e]; f[x] = f[y] = (f[x] + f[y]) / 2
            t += .1
        out.append(t / math.log(n))
    print(f"  n = {n:5d}: {np.mean(out):.2f}")
# boundary of sets of at most half of the torus: at least 2 (1 - 2^(-1/d)) |S|^(1-1/d) edges
def edge_ok(A):
    s, d = int(A.sum()), A.ndim
    return not 0 < s <= A.size / 2 or sum(int((A != np.roll(A, 1, a)).sum()) for a in range(d)) >= 2 * (1 - 2 ** (-1 / d)) * s ** (1 - 1 / d)
assert all(edge_ok(np.array([b >> i & 1 for i in range(9)], bool).reshape(3, 3)) for b in range(512))
for m, d in ((8, 1), (8, 2), (4, 3), (6, 3)):
    for sh in itertools.product(range(1, m + 1), repeat=d):
        A = np.zeros((m,) * d, bool); A[tuple(slice(0, k) for k in sh)] = True; assert edge_ok(A)
    assert all(edge_ok(rng.random((m,) * d) < .6 * rng.random()) for _ in range(1000))
print("all checks passed")
