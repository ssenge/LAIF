"""Weight matching (Re-Basin objective) for two 2-hidden-layer MLPs contains Balanced Complete Bipartite Subgraph.
Checks, with asserts and fixed seeds: (1) permuting hidden units preserves the function and the objective identity ||W-pi W'||^2 = ||W||^2+||W'||^2-2<W,pi W'>;
(2) on the reduction instances, max_{P1,P2} F = const + (largest k x k all-ones block size reached) and F = const + k^2 iff G has a K_{k,k};
(3) alternating exact maximisation (one LAP per layer) is stuck at overlap 0 on an instance whose optimum is k^2."""
import itertools, numpy as np
from scipy.optimize import linear_sum_assignment
rng = np.random.default_rng(0)
def pm(p): M = np.zeros((len(p), len(p))); M[np.arange(len(p)), p] = 1; return M
# (1) permutation invariance of function and distance identity (d=3 inputs, n=4 hidden units, o=2 outputs)
d, n, o = 3, 4, 2; W1, W2, W3 = rng.normal(size=(n, d)), rng.normal(size=(n, n)), rng.normal(size=(o, n)); x = rng.normal(size=(d, 7)); relu = lambda z: np.maximum(z, 0)
f = lambda a, b, c: c @ relu(b @ relu(a @ x))
for _ in range(20):
    P1, P2 = pm(rng.permutation(n)), pm(rng.permutation(n))
    assert np.allclose(f(W1, W2, W3), f(P1 @ W1, P2 @ W2 @ P1.T, W3 @ P2.T))
    V1, V2, V3 = rng.normal(size=(n, d)), rng.normal(size=(n, n)), rng.normal(size=(o, n))
    lhs = ((W1 - P1 @ V1) ** 2).sum() + ((W2 - P2 @ V2 @ P1.T) ** 2).sum() + ((W3 - V3 @ P2.T) ** 2).sum()
    inner = (W1 * (P1 @ V1)).sum() + (W2 * (P2 @ V2 @ P1.T)).sum() + (W3 * (V3 @ P2.T)).sum()
    assert np.isclose(lhs, (W1 ** 2).sum() + (W2 ** 2).sum() + (W3 ** 2).sum() + (V1 ** 2).sum() + (V2 ** 2).sum() + (V3 ** 2).sum() - 2 * inner)
# (2) reduction instances
def has_biclique(A, k):
    n = len(A)
    return any(all(A[i][j] for i in S for j in T) for S in itertools.combinations(range(n), k) for T in itertools.combinations(range(n), k))
def max_overlap(A, B):
    n = len(A); best = 0; perms = [np.array(p) for p in itertools.permutations(range(n))]
    for p in perms:
        PB = B[np.argsort(p)]                       # row permutation of B
        for q in perms: best = max(best, int((A * PB[:, np.argsort(q)]).sum()))
    return best
n = 5; checked = 0
for k in (2, 3):
    B = np.zeros((n, n)); B[:k, :k] = 1
    for _ in range(25):
        A = (rng.random((n, n)) < rng.choice([0.5, 0.7, 0.85])).astype(float)
        m = max_overlap(A, B); assert (m == k * k) == has_biclique(A, k) and m <= k * k; checked += 1
print("reduction instances checked:", checked)
# (2b) full objective with all-ones W1,W1',W3,W3' (d=3, o=2): F = n*d + o*n + <A, P2 B P1^T>
n, d, o, k = 5, 3, 2, 2; B = np.zeros((n, n)); B[:k, :k] = 1
for _ in range(10):
    A = (rng.random((n, n)) < 0.6).astype(float); P1, P2 = pm(rng.permutation(n)), pm(rng.permutation(n))
    F = (np.ones((n, d)) * (P1 @ np.ones((n, d)))).sum() + (A * (P2 @ B @ P1.T)).sum() + (np.ones((o, n)) * (np.ones((o, n)) @ P2.T)).sum()
    assert np.isclose(F, n * d + o * n + (A * (P2 @ B @ P1.T)).sum())
# (3) alternating exact best responses (one LAP per layer, as in coordinate ascent over layers)
def overlap(A, B, rho, kap): return float(sum(A[rho[i], kap[j]] * B[i, j] for i in range(len(B)) for j in range(len(B))))
def alternate(A, B, rho, kap, rounds=10):
    n = len(A); hist = [overlap(A, B, rho, kap)]
    for _ in range(rounds):
        G = np.array([[sum(A[a, kap[j]] * B[i, j] for j in range(n)) for a in range(n)] for i in range(n)]); rho = linear_sum_assignment(-G)[1]
        H = np.array([[sum(A[rho[i], b] * B[i, j] for i in range(n)) for b in range(n)] for j in range(n)]); kap = linear_sum_assignment(-H)[1]
        hist.append(overlap(A, B, rho, kap))
    return hist
for _ in range(10):  # monotone on random instances
    A = (rng.random((6, 6)) < 0.5).astype(float); B = (rng.random((6, 6)) < 0.5).astype(float); h = alternate(A, B, rng.permutation(6), rng.permutation(6))
    assert all(h[t + 1] >= h[t] - 1e-9 for t in range(len(h) - 1))
n, k = 6, 2; A = np.zeros((n, n)); A[4:6, 4:6] = 1; B = np.zeros((n, n)); B[:k, :k] = 1
h = alternate(A, B, np.arange(n), np.arange(n)); assert max(h) == 0 and max_overlap(A, B) == k * k
print("alternating maximisation stays at 0, optimum", k * k)

# (3b) strict fixed point, valid for every tie-breaking: a perfect matching on the first k rows/columns, a K_{k,k} on rows/columns k..2k-1.
n, k = 8, 3; A = np.zeros((n, n)); A[range(k), range(k)] = 1; A[k:2 * k, k:2 * k] = 1; B = np.zeros((n, n)); B[:k, :k] = 1
assert overlap(A, B, np.arange(n), np.arange(n)) == k and overlap(A, B, np.arange(k, 2 * k).tolist() + [i for i in range(n) if not k <= i < 2 * k], np.arange(k, 2 * k).tolist() + [i for i in range(n) if not k <= i < 2 * k]) == k * k
def alternate_noisy(A, B, rho, kap, seed, rounds=6):
    r = np.random.default_rng(seed); n = len(A); best = overlap(A, B, rho, kap)
    for _ in range(rounds):
        G = np.array([[sum(A[a, kap[j]] * B[i, j] for j in range(n)) for a in range(n)] for i in range(n)]) + 1e-6 * r.random((n, n)); rho = linear_sum_assignment(-G)[1]
        H = np.array([[sum(A[rho[i], b] * B[i, j] for i in range(n)) for b in range(n)] for j in range(n)]) + 1e-6 * r.random((n, n)); kap = linear_sum_assignment(-H)[1]
        best = max(best, overlap(A, B, rho, kap))
    return best
assert all(alternate_noisy(A, B, np.arange(n), np.arange(n), s) == k for s in range(20))
print("strict fixed point: value", k, "for 20 random tie-breakings, optimum", k * k)
