"""Exact-gap check of PROOF.md Theorem 3 for n = 6..14 on trees with two marked leaves (functions invariant under S_{n-2}).

This quotient contains the representations (n), (n-1,1), (n-2,2), (n-2,1,1), hence all three candidates 4n-4, 2n+15, 42 of the minimum.
Leaves: 0 and 1 marked, 2 = unmarked. Trees are nested tuples hanging from their smallest marked leaf.
"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh


def srt(a, b):
    return (a, b) if repr(a) <= repr(b) else (b, a)


def ins(t, c):
    """All insertions of a leaf of colour c at an edge (one edge above each node)."""
    yield srt(t, c)
    if isinstance(t, tuple):
        a, b = t
        for s in ins(a, c):
            yield srt(s, b)
        for s in ins(b, c):
            yield srt(a, s)


def dels(t):
    """(colour, rest) for each leaf below the root leaf; t is a tuple."""
    a, b = t
    for x, y in ((a, b), (b, a)):
        if isinstance(x, tuple):
            for c, s in dels(x):
                yield c, srt(s, y)
        else:
            yield x, y


def reroot(root, t, target):
    """The same tree hanging from leaf colour `target`, which occurs once in t."""
    if t == target:
        return root
    a, b = t
    if not has(a, target):
        a, b = b, a
    return reroot(srt(root, b), a, target)


def has(t, c):
    return t == c if not isinstance(t, tuple) else has(t[0], c) or has(t[1], c)


def step(state, memo):
    """n(2n-5) times the transition row of the tree 0 -- state."""
    row = {}
    todo = [(c, 0, s) for c, s in dels(state)]
    a, b = state                                  # delete the root leaf 0: the rest hangs from leaf 1
    if not has(a, 1):
        a, b = b, a
    todo.append((0, 1, reroot(b, a, 1)))
    for c, root, s in todo:
        key = (c, root, s)
        if key not in memo:
            memo[key] = [r if root == 0 else reroot(1, r, 0) for r in ins(s, c)]
        for r in memo[key]:
            row[r] = row.get(r, 0)+1
    return row


states, nmax = {(1, 2)}, int(sys.argv[1]) if len(sys.argv) > 1 else 13
for n in range(4, nmax+1):
    states = {s for t in states for s in ins(t, 2)}
    if n < 6:
        continue
    idx, memo = {s: i for i, s in enumerate(states)}, {}
    I, J, X = [], [], []
    for s, i in idx.items():
        row = step(s, memo)
        assert sum(row.values()) == n*(2*n-5)
        for r, w in row.items():
            I.append(i); J.append(idx[r]); X.append(float(w))
    N = len(idx)
    A = csr_matrix((X, (I, J)), shape=(N, N))
    S = A.multiply(A.T).sqrt().tocsr()            # symmetrised by reversibility
    k = min(12, N-2)
    ev = np.sort(eigsh(S, k=k, which='LA', return_eigenvectors=False))[::-1]
    gaps = n*(2*n-5) - ev
    assert abs(gaps[0]) < 1e-6 and abs(gaps - np.round(gaps)).max() < 1e-5
    assert round(gaps[1]) == min(4*n-4, 2*n+15, 42), (n, gaps)
    assert {4*n-4, 2*n+15, 42} <= set(np.round(gaps).astype(int)), (n, gaps)
    print('n = %d: %d trees with two marked leaves, lowest n(2n-5)(1 - eigenvalue):' % (n, N), np.round(gaps).astype(int))
