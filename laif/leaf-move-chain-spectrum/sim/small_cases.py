"""Exact small cases for the leaf-move chain on cladograms (labelled, n = 4..7) and its shape chain.

Checks (asserts):
 1. shape chain: U_n D_{n+1} = a_n D_n U_{n-1} + (1-a_n) I, and its spectrum 1 - j(2j-5)/(n(2n-5)), multiplicity t_j - t_{j-1};
 2. labelled chain: d_shape(T) <= d_lab(T) <= d_shape(T) + eps_n(T), eps_n from random transpositions (PROOF.md, Theorem 1);
 3. eigenvalues of the labelled chain outside the shape spectrum are at most sqrt(1 - 1/(2n-5)).
"""
from fractions import Fraction as F
from math import factorial, sqrt
import numpy as np


def canon(adj, labelled):
    """Canonical nested tuple; leaves are the nodes 0..n-1 (n = number of leaves), inner nodes are larger."""
    def rec(v, p):
        kids = sorted((rec(w, v) for w in adj[v] if w != p), key=repr)
        return (v,) if len(kids) == 0 and labelled else tuple(kids)
    leaves = [v for v in adj if len(adj[v]) == 1]
    if labelled:
        r = min(leaves)
        return rec(adj[r][0], r)
    return min(rec(adj[r][0], r) for r in leaves)


def remove(adj, l):
    A = {v: list(w) for v, w in adj.items()}
    u, = A.pop(l)
    a, b = [w for w in A.pop(u) if w != l]
    A[a][A[a].index(u)] = b
    A[b][A[b].index(u)] = a
    return A


def insert(adj, l, e):
    a, b = e
    A = {v: list(w) for v, w in adj.items()}
    u = max(max(A), 1000) + 1
    A[a][A[a].index(b)] = u
    A[b][A[b].index(a)] = u
    A[u] = [a, b, l]
    A[l] = [u]
    return A


def edges(adj):
    return [(a, b) for a in adj for b in adj[a] if a < b]


def leaves(adj):
    return [v for v in adj if len(adj[v]) == 1]


START = {0: [1], 1: [0]}


def all_labelled(n):
    level = [START]
    for k in range(2, n):
        level = [insert(A, k, e) for A in level for e in edges(A)]
    return level


def shapes(nmax):
    out, level = {}, {canon(START, False): START}
    out[2] = level
    for n in range(2, nmax):
        nxt = {}
        for A in level.values():
            for e in edges(A):
                B = insert(A, n, e)
                nxt.setdefault(canon(B, False), relabel(B))
        out[n+1] = level = nxt
    return out


def relabel(A):
    ls = sorted(leaves(A))
    m = {v: i for i, v in enumerate(ls)}
    m.update({v: 1000+i for i, v in enumerate(sorted(set(A)-set(ls)))})
    return {m[v]: [m[w] for w in A[v]] for v in A}


def mat(rows, src, dst, f):
    """f(tree) yields targets, all equally likely."""
    M = [[F(0)]*len(dst) for _ in src]
    idx = {c: i for i, c in enumerate(dst)}
    for i, A in enumerate(rows):
        L = list(f(A))
        for c in L:
            M[i][idx[c]] += F(1, len(L))
    return M


def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x*y for x, y in zip(r, c) if x and y) for c in Bt] for r in A]


def rank(M):
    M, r = [list(x) for x in M], 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r+1, len(M)):
            if M[i][c]:
                q = M[i][c]/M[r][c]
                M[i] = [x-q*y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def check_shapes(nmax):
    S = shapes(nmax)
    U, D = {}, {}
    for n in range(3, nmax+1):
        U[n-1] = mat(S[n-1].values(), S[n-1], S[n], lambda A: (canon(insert(A, 5000, e), False) for e in edges(A)))
        D[n] = mat(S[n].values(), S[n], S[n-1], lambda A: (canon(remove(A, l), False) for l in leaves(A)))
    for n in range(3, nmax):
        a, t = F(n*(2*n-5), (n+1)*(2*n-3)), len(S[n])
        L, R = mul(U[n], D[n+1]), mul(D[n], U[n-1])
        assert all(L[i][j] == a*R[i][j] + (1-a)*(i == j) for i in range(t) for j in range(t))
    for n in range(4, nmax+1):
        P, t = mul(D[n], U[n-1]), len(S[n])
        tot = 0
        for j in range(3, n+1):
            lam = F(1) if j == 3 else 1 - F(j*(2*j-5), n*(2*n-5))
            mult = t - rank([[P[a][b] - lam*(a == b) for b in range(t)] for a in range(t)])
            assert mult == (1 if j == 3 else len(S[j]) - len(S[j-1])), (n, j, mult)
            tot += mult
        assert tot == t
    print('shape chain: relation for n = 3..%d, full spectrum for n = 4..%d; t_n =' % (nmax-1, nmax), [len(S[n]) for n in range(3, nmax+1)])


def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield ()
    for k in range(min(n, m), 0, -1):
        for p in partitions(n-k, k):
            yield (k,)+p


def dim(p):
    q = [sum(1 for x in p if x > j) for j in range(p[0])]
    h = 1
    for i, r in enumerate(p):
        for j in range(r):
            h *= r-j-1 + q[j]-i-1 + 1
    return factorial(sum(p))//h


def eps(n, T):
    """0.5*sqrt(sum_{rho != trivial} d_rho^2 (1 - p(1-r_rho)/2)^T), p = (n-1)/(2n-5), r_rho = normalised character of a transposition."""
    p, s = (n-1)/(2*n-5), 0.0
    for la in partitions(n):
        if la == (n,):
            continue
        r = sum(j-i for i, m in enumerate(la) for j in range(m)) * 2/(n*(n-1))
        s += dim(la)**2 * (1-p*(1-r)/2)**T
    return 0.5*sqrt(s)


def check_labelled(n):
    trees = all_labelled(n)
    idx = {canon(A, True): i for i, A in enumerate(trees)}
    N = len(trees)
    assert len(idx) == N
    P = np.zeros((N, N))
    for i, A in enumerate(trees):
        for l in range(n):
            B = remove(A, l)
            E = edges(B)
            assert len(E) == 2*n-5
            for e in E:
                P[i, idx[canon(insert(B, l, e), True)]] += 1
    assert (P == P.T).all()
    P /= n*(2*n-5)
    sh = [canon(A, False) for A in trees]
    cls = sorted(set(sh))
    G = np.array([[float(s == c) for c in cls] for s in sh])     # tree -> shape
    piS = G.sum(0)/N
    ev = np.linalg.eigvalsh(P)
    shape_ev = np.linalg.eigvals((G/G.sum(0)).T @ P @ G).real
    rest = list(ev)
    for x in shape_ev:
        rest.pop(int(np.argmin([abs(x-y) for y in rest])))
    top = max(rest)
    assert top <= sqrt(1-1/(2*n-5)) + 1e-12
    Q, worst = np.eye(N), 0
    for T in range(1, 8*n*n):
        Q = Q @ P
        dl = 0.5*np.abs(Q-1/N).sum(1).max()
        ds = 0.5*np.abs(Q @ G - piS).sum(1).max()
        assert ds <= dl + 1e-12 and dl <= ds + eps(n, T) + 1e-12, (n, T, dl, ds, eps(n, T))
        if dl < 1e-9:
            break
    print('labelled n = %d: %d trees, %d shapes, second eigenvalue %.6f; shape eigenvalues %s; largest label eigenvalue %.6f = 1 - %.4f/(2n-5), bound %.6f' % (
        n, N, len(cls), ev[-2], np.round(sorted(shape_ev)[::-1], 6), top, (1-top)*(2*n-5), sqrt(1-1/(2*n-5))))


if __name__ == '__main__':
    check_shapes(11)
    for n in (4, 5, 6, 7):
        check_labelled(n)
