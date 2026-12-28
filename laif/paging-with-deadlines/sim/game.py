# Exact game for the fixed algorithm: nodes = (type, normalised exact offline cost function), the adversary chooses which hole expires.
# args: k, mode (all = every choice the text allows, first = one fixed choice, fifo = control), time limit in seconds (then TRUNCATED: nodes not expanded have no moves)
import sys, time
from alg import *
from table import states
from mean import solve
k, mode, limit = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]); V = fs(range(k + 2)); INF = 10 ** 6; T0 = time.time()
S = [tuple(sorted(X.items())) for X in states(V, {0, 1})]; idx = {x: i for i, x in enumerate(S)}
nb = [[idx[tuple(sorted({q: dict(x)[q], z: 'c' if z < 2 else 'n'}.items()))] for (q, _) in x for z in V - {x[0][0], x[1][0]}] for x in S]

def close(w):
    c = min(w)
    while c < INF and c <= max(v for v in w if v < INF):
        for i, v in enumerate(w):
            if v == c:
                for j in nb[i]:
                    if w[j] > c + 1: w[j] = c + 1
        c += 1
    return w

def canon(t, d):
    """d: dict offline state (tuple of (page, status)) -> cost, for the hole pair of t; result: type and cost list with holes renamed to 0, 1"""
    r = {p: (p != t[1], p != t[2], roles(t, p)) for p in V}
    inv = {p: [] for p in V}
    for ((p, a), (q, b)), c in d.items():
        inv[p].append((c, a, r[q], b)); inv[q].append((c, b, r[p], a))
    m = {p: i for i, p in enumerate(sorted(V, key=lambda p: (r[p], sorted(inv[p]))))}
    w = [INF] * len(S)
    for x, c in d.items():
        i = idx[tuple(sorted((m[p], s) for p, s in x))]; w[i] = min(w[i], c)
    return rename(t, m), w

def successors(t, w):
    for e in (0, 1):
        for nt, sw, _ in steps(t, e, V):
            d = {}
            for x, c in zip(S, w):
                X = dict(x)
                if X.get(e) == 'd' or c >= INF: continue
                H, Y = online({0, 1}, X, sw); y = tuple(sorted(Y.items())); d[y] = min(d.get(y, INF), c)
            assert H == {nt[1], nt[2]}
            full = {}                                   # close first, so that the renaming sees the final numbers
            full = closure(d, H)
            lo = min(full.values()); ct, cw = canon(nt, {x: c - lo for x, c in full.items()})
            yield (ct, tuple(cw)), len(sw), lo
            if mode == 'first': break

def closure(d, H):
    d = dict(d); c = min(d.values())
    while c <= max(d.values()):
        for x in [x for x, v in d.items() if v == c]:
            for (q, s), (o, _) in ((x[0], x[1]), (x[1], x[0])):
                for z in V:
                    if z == q or z == o: continue
                    zs = (z, 'c' if z in H else 'n'); y = ((q, s), zs) if q < z else (zs, (q, s))
                    if d.get(y, INF) > c + 1: d[y] = c + 1
        c += 1
    return d

w0 = [INF] * len(S); w0[idx[((0, 'd'), (1, 'd'))]] = 0
t0 = ('F', 0, 1, tuple(range(2, k + 2))) if mode == 'fifo' else ('D', 0, 1)
start = canon(t0, dict(zip(S, close(w0)))); start = (start[0], tuple(start[1]))
num = {start: 0}; todo = [start]; edges = []; full = True; i = 0
while i < len(todo):
    if time.time() - T0 > limit: full = False; edges += [[]] * (len(todo) - i); break
    t, w = todo[i]; i += 1; out = []
    for s, f, d in successors(t, w):
        if s not in num:
            num[s] = len(todo); todo.append(s)
        out.append((num[s], 2 * f - (2 * k + 1) * d, d))
    edges.append(out)
pot, tight = solve(edges, 100 * k + 1000)
types = {t[0] for t, _ in todo}
print('k', k, mode, 'nodes', len(todo), 'complete' if full else 'TRUNCATED after %d' % i, 'types', sorted(types), 'max spread', max(c for _, w in todo for c in w if c < INF),
      '| value above k+1/2: ' + ('YES' if pot is None else 'no'), '| cycle with exactly k+1/2:', tight, '| potential at start', pot and pot[0], '| seconds', round(time.time() - T0), flush=True)
if mode == 'fifo':
    pot, tight = solve([[(v, (w + (2 * k + 1) * d) // 2 - (k + 1) * d, d) for v, w, d in es] for es in edges], 1000 * k)
    print('   control FIFO: above k+1:', pot is None, ', exactly k+1:', tight)
