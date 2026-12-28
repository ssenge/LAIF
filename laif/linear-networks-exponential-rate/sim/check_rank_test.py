"""Exact test of Theorem 3 (rank formula and rank test) in the unsaturated case, modulo a prime.

A tuple C_N, ..., C_1 with product F = M is a minimizer of |C_N...C_1 - M|^2/2 with zero residual,
so its Hessian is J^T J with J the derivative of the product map. Every tuple is, up to changes of basis
in the layers, a direct sum of strands [a, b] (a one-dimensional space passed on from layer a to layer b).
All strand types of small networks are enumerated. Checked for each:
  rank J = r (d_0 + d_N - r) + sum over j <= i of n_j m_i,
  no pair (3)  <=>  the kernel dimension of J equals the local dimension of the set of minimizers.
The local dimension is computed independently of the paper's coordinates. Tuples of one strand type form an
orbit of the group of basis changes, of dimension sum d_i^2 - dim End, where a nonzero map from strand
[a, b] to strand [c, e] exists exactly for c <= a <= e <= b. An orbit has the given orbit in its closure
exactly when all its partial products have at least the given ranks. The product runs over all matrices of
rank r on the orbit, which leaves the dimension minus r (d_0 + d_N - r) for a fixed product.
"""
import itertools, random

Q = 2_147_483_647
random.seed(1)

def mul(A, B, n):  # n = inner size, needed when it is the only size known
    return [[sum(a[k] * B[k][j] for k in range(n)) % Q for j in range(len(B[0]))] for a in A]

def rank(A):
    A = [row[:] for row in A]; rk = 0
    for c in range(len(A[0]) if A else 0):
        p = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if p is None: continue
        A[rk], A[p] = A[p], A[rk]
        inv = pow(A[rk][c], -1, Q)
        for i in range(rk + 1, len(A)):
            if A[i][c]:
                f = A[i][c] * inv % Q
                A[i] = [(x - f * y) % Q for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk

def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def rnd(n, m): return [[random.randrange(Q) for _ in range(m)] for _ in range(n)]

def inverse(A):
    n = len(A); M = [r[:] + e for r, e in zip(A, eye(n))]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c]); M[c], M[p] = M[p], M[c]
        inv = pow(M[c][c], -1, Q); M[c] = [x * inv % Q for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]; M[i] = [(x - f * y) % Q for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]

def products(C, d):
    N = len(C)
    P = [eye(d[0])]
    for i in range(N): P.append(mul(C[i], P[-1], d[i]))
    S = [eye(d[N])]
    for i in reversed(range(N)): S.append(mul(S[-1], C[i], d[i + 1]))
    return P, S[::-1]            # P[i] = C_i...C_1,  S[i] = C_N...C_{i+1}

def jac_rank(C, d):
    P, S = products(C, d)
    rows = []
    for i in range(len(C)):      # variation E_ab of layer i+1 gives column a of S times row b of P
        for a in range(d[i + 1]):
            for b in range(d[i]):
                rows.append([S[i + 1][x][a] * P[i][b][y] % Q for x in range(d[-1]) for y in range(d[0])])
    return rank(rows)

def fibre_dim(mult, d):
    end = sum(x * y for (a, b), x in mult.items() for (c, e), y in mult.items() if c <= a <= e <= b)
    r = mult[(0, len(d) - 1)]
    return sum(n * n for n in d) - end - r * (d[0] + d[-1] - r)

def part_ranks(mult, N):
    return [sum(c for (a, b), c in mult.items() if a <= i and j <= b) for i in range(N + 1) for j in range(i + 1, N + 1)]

def strand_sums(d):
    N = len(d) - 1
    types = [(a, b) for a in range(N + 1) for b in range(a, N + 1)]
    def rec(k, left):
        if k == len(types):
            if not any(left): yield {}
            return
        a, b = types[k]
        for c in range(min(left[a:b + 1]) + 1):
            new = [x - c if a <= i <= b else x for i, x in enumerate(left)]
            for rest in rec(k + 1, new): yield {**rest, types[k]: c}
    yield from rec(0, list(d))

counts = {True: 0, False: 0}
for d in [d for N, top in ((2, 3), (3, 3), (4, 2)) for d in itertools.product(range(1, top + 1), repeat=N + 1)]:
    N = len(d) - 1
    types = [(t, part_ranks(t, N), fibre_dim(t, d)) for t in strand_sums(d)]
    total = sum(d[i] * d[i + 1] for i in range(N))
    for mult, ranks, _ in types:
        r = mult[(0, N)]
        if r == min(d): continue          # saturated: outside this test
        pos = [0] * (N + 1); C = [[[0] * d[i] for _ in range(d[i + 1])] for i in range(N)]
        for (a, b), c in mult.items():
            for _ in range(c):
                for i in range(a, b): C[i][pos[i + 1]][pos[i]] = 1
                for i in range(a, b + 1): pos[i] += 1
        G = [rnd(n, n) for n in d]
        C = [mul(mul(G[i + 1], C[i], d[i + 1]), inverse(G[i]), d[i]) for i in range(N)]
        P, S = products(C, d)
        l = [rank(p) for p in P]; s = [rank(x) for x in S]
        assert l[N] == s[0] == r
        m = [None] + [l[i - 1] - l[i] for i in range(1, N + 1)]
        n = [None] + [s[i] - s[i - 1] for i in range(1, N + 1)]
        h = [d[i] - l[i] - s[i] + r for i in range(N + 1)]
        rk = jac_rank(C, d)
        assert rk == r * (d[0] + d[N] - r) + sum(n[j] * m[i] for i in range(1, N + 1) for j in range(1, i + 1))
        pair = any(m[i] * n[j] > 0 and all(h[k] > 0 for k in range(i, j)) for i in range(1, N + 1) for j in range(i + 1, N + 1))
        local = max(f for t, q, f in types if t[(0, N)] == r and all(x >= y for x, y in zip(q, ranks)))
        assert local <= total - rk and (local == total - rk) == (not pair), (d, mult)
        counts[pair] += 1
print("minimizer types checked: %d without a pair (Morse-Bott), %d with a pair" % (counts[False], counts[True]))
assert min(counts.values()) > 100
