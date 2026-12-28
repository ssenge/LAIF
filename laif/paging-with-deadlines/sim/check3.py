"""Check of Theorem 3 (PROOF.md, Section 7): both tables for k = 1 and three pages, by exact closure under offline moves."""
from itertools import product
INF = 99
# ---- upper bound: key (page, frozenset of visited holes); names x, p, q
rows = {  # V, then c(x), c(x|p), c(x|q), c(x|pq), c(p|p), c(p|pq), c(q|q), c(q|pq)
    'alpha': (0, 0, 2, 2, 3, 1, 2, 1, 2), 'beta': (2, 0, 1, 2, 3, 1, 2, 1, 2),
    'gamma': (4, 0, 1, 1, 2, 1, 1, 0, 2), 'delta': (3, 0, 1, 2, 2, 0, 2, 1, 1)}
def table(name, x, p, q):
    v = rows[name][1:]; f = frozenset
    return dict(zip([(x, f()), (x, f(p)), (x, f(q)), (x, f(p + q)), (p, f(p)), (p, f(p + q)), (q, f(q)), (q, f(p + q))], v))
def closed(c, x):
    for (z, A), w in c.items():
        for r in 'xpq':
            if r != z and c[(r, A | ({r} - {x}))] > w + 1: return False
    return True
steps = [  # state, expiring hole, pages visited, increase of B, new state, its (online page, first hole, second hole)
    ('alpha', 'p', 'p', 1, 'beta', 'pqx'), ('alpha', 'q', 'q', 1, 'beta', 'qpx'), ('beta', 'p', 'p', 1, 'gamma', 'pqx'), ('beta', 'q', 'q', 1, 'beta', 'qpx'),
    ('gamma', 'p', 'qp', 1, 'delta', 'pxq'), ('gamma', 'q', 'q', 0, 'alpha', 'qpx'), ('delta', 'p', 'p', 0, 'alpha', 'pqx'), ('delta', 'q', 'pq', 1, 'alpha', 'qpx')]
for n in rows: assert closed(table(n, *'xpq'), 'x'), n
for n, e, path, b, new, names in steps:
    old, nw = table(n, *'xpq'), table(new, *names)
    for (z, A), w in old.items():
        if e not in A: continue
        pages = ('x' + path); H = set('xpq') - {'x'}; A2 = set(A)
        for u, v in zip(pages, pages[1:]):                 # online moves u -> v: the window of v ends, the window of u starts
            H = H - {v} | {u}; A2 -= {v}; A2 = A2 - {u} | ({u} if z == u else set())
        assert w >= nw[(z, frozenset(A2))] + b, (n, e, z, A, w)
    assert 3 * len(path) - 5 * b + rows[new][0] <= rows[n][0], (n, e)
print('upper bound: 4 states, 8 steps, all checks passed')
# ---- lower bound: key (page, served subset of open requests); pages x, y, z, first expiry y
low = {'I': (6, '011', '212', '221', '322'), 'II': (4, '011', '112', '221', '322'), 'III': (2, '110', '112', '110', '212'),
       'IV': (0, '010', '011', '110', '211'), 'V': (3, '101', '101', '221', '221')}
moves = {'I': ((1, 'II'), (1, 'I')), 'II': ((1, 'III'), (1, 'V')), 'III': ((1, 'IV'), (1, 'V')), 'IV': ((0, 'III'), (0, 'V')), 'V': ((0, 'I'), (0, 'I'))}
def ltab(name): return {(pg, S): int(low[name][1 + i][j]) for i, S in enumerate(['', 'y', 'z', 'yz']) for j, pg in enumerate('xyz')}
for n in low:
    old = ltab(n)
    for way in (0, 1):
        D, new = moves[n][way]
        order = 'yzx' if way == 0 else 'yxz'               # new online page, first expiring page, other page
        W = {}
        for pg in 'xyz':                                   # survivors have served y; request of z stays open only in the direct case
            for S, T in ((('y', ''), ('yz', 'z')) if way == 0 else (('y', ''), ('yz', ''))):
                W[(pg, T)] = min(W.get((pg, T), INF), old[(pg, S)] - D)
        full = {(pg, S): W.get((pg, S), INF) for pg in 'xyz' for S in ('', 'z', 'x', 'xz')}
        for _ in range(9):                                 # offline moves after the new requests have arrived
            for (pg, S), r in product(list(full), 'xyz'):
                T = ''.join(sorted(set(S) | ({r} & set('xz')))); full[(r, T)] = min(full[(r, T)], full[(pg, S)] + (r != pg))
        tgt = ltab(new); name = dict(zip('xyz', order))
        for (pg, S), w in tgt.items():
            S2 = set(name[c] for c in S)                   # "served" means: at least these requests are served
            assert min(full[(name[pg], T)] for T in ('', 'z', 'x', 'xz') if S2 <= set(T)) <= w, (n, way, pg, S, w)
        assert 3 * (1 + way) - 5 * D >= low[new][0] - low[n][0], (n, way)
print('lower bound: 5 states, 10 steps, all checks passed')
