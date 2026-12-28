# One cache slot. Exact offline cost function w[(z, S)]: schedule at page z that served the open requests of the holes in S (bitmask).
import sys, time
from itertools import combinations
from mean import solve
INF = 10 ** 6

def close(w, n, A):
    w = dict(w); c = min(w.values())
    while c <= max(w.values()):
        for z, S in [s for s, v in w.items() if v == c]:
            for r in range(n):
                if r != z:
                    s = (r, S | (1 << r) if r != A else S)
                    if w.get(s, INF) > c + 1: w[s] = c + 1
        c += 1
    return w

def step(w, n, A, u, T):
    """hole u expires, the online algorithm at A visits the holes T and ends at u; every new hole and every page of T gets a new request at once"""
    d = {}
    for (z, S), v in w.items():
        if not S >> u & 1: continue
        S &= ~(1 << u)
        for p in T: S &= ~(1 << p)
        if z == A or z in T: S |= 1 << z
        d[z, S] = min(d.get((z, S), INF), v)
    d = close(d, n, u); lo = min(d.values())
    return {s: v - lo for s, v in d.items()}, lo

def rename(w, m):
    return frozenset(((m[z], sum(1 << m[p] for p in m if S >> p & 1)), v) for (z, S), v in w.items())

def explore(start, succ, limit=10 ** 9):
    num, todo, edges = {start: 0}, [start], []; i = 0
    while i < len(todo):
        out = []
        for s, f, d in succ(todo[i]):
            if s not in num: num[s] = len(todo); todo.append(s); assert len(todo) < limit, 'too many states'
            out.append((num[s], f, d))
        edges.append(out); i += 1
    return todo, edges

def weights(edges, a, b): return [[(v, a * f + b * d, d) for v, f, d in es] for es in edges]

def fresh(n, A): return close({(A, 0): 0}, n, A)

def subsets(X): return (c for r in range(len(X) + 1) for c in combinations(X, r))

def theorem2(n):
    """situations of Section 6; node = (situation, names, w), online page renamed to 0; every free choice in the proof is explored"""
    def succ(node):
        sit, names, w = node; w = dict(w); A = 0; holes = range(1, n)
        us = {'F': holes, 'H': names[:1], 'N': names[1:2], 'Q': names[:1], 'M': [v for v in holes if v not in names], 'K': names[:1]}[sit]
        for u in us:
            for T in subsets([p for p in holes if p != u]):
                free = [c for c in holes if c != u and c not in T]
                if sit == 'F': new = [('H', (c,)) for c in free] or [('F', ())]
                elif sit == 'H': new = [('N', (A, d)) for d in free] or [('M', (A,))]
                elif sit == 'N':
                    p = names[0]
                    new = [('Q', (p, A))] if p not in T else [('N', (A, x)) for x in free] or [('M', (A,))]
                elif sit == 'Q': new = [('N', (A, names[1]))] if names[1] not in T else [('M', (A,))]
                elif sit == 'M': new = [('K', names)] if names[0] not in T else [('H', (x,)) for x in free] or [('F', ())]
                else: new = [('M', (A,))]
                w2, lo = step(w, n, A, u, T)
                for s, nm in new:
                    order = [u] + list(nm) + [p for p in range(n) if p != u and p not in nm]; m = {p: i for i, p in enumerate(order)}
                    yield (s, tuple(m[p] for p in nm), rename(w2, m)), len(T) + 1, lo
    todo, edges = explore(('F', (), rename(fresh(n, 0), {p: p for p in range(n)})), succ, 400000)
    pot, tight = solve(weights(edges, -1, 2), 1000)
    print('Theorem 2, n', n, 'nodes', len(todo), 'online can beat 2:', pot is None, 'cycle with exactly 2:', tight, 'max of 2 OPT - ALG', pot and pot[0], flush=True)

def theorem3():
    # upper bound: algorithm with four states; (state, p, q, w) with p = older hole or f, q = newer hole or g, online page 0
    def succ(node):
        st, p, q, w = node; w = dict(w)
        for u in (p, q):
            o = q if u == p else p; x = 0
            if st == 'alpha': T, new = (), ('beta', o, x)
            elif st == 'beta': T, new = (), (('gamma' if u == p else 'beta'), o, x)
            elif st == 'gamma': T, new = ((q,), ('delta', x, q)) if u == p else ((), ('alpha', o, x))
            else: T, new = ((), ('alpha', o, x)) if u == p else ((p,), ('alpha', o, x))
            w2, lo = step(w, 3, 0, u, T); m = {u: 0, new[1]: 1, new[2]: 2}
            yield (new[0], 1, 2, rename(w2, m)), len(T) + 1, lo
    todo, edges = explore(('alpha', 1, 2, rename(fresh(3, 0), {0: 0, 1: 1, 2: 2})), succ)
    pot, tight = solve(weights(edges, 3, -5), 1000)
    print('Theorem 3 upper: nodes', len(todo), 'above 5/3:', pot is None, 'cycle with exactly 5/3:', tight, 'max of 3 ALG - 5 OPT', pot and pot[0])
    # lower bound: x = 0 online, y = 1 expires next, z = 2 last
    def succ(w):
        w = dict(w)
        for T, m in (((), {1: 0, 2: 1, 0: 2}), ((2,), {1: 0, 0: 1, 2: 2})):
            w2, lo = step(w, 3, 0, 1, T); yield rename(w2, m), len(T) + 1, lo
    todo, edges = explore(rename(fresh(3, 0), {0: 0, 1: 1, 2: 2}), succ)
    pot, tight = solve(weights(edges, -3, 5), 1000)
    print('Theorem 3 lower: nodes', len(todo), 'online can beat 5/3:', pot is None, 'cycle with exactly 5/3:', tight, 'max of 5 OPT - 3 ALG', pot and pot[0], flush=True)

if __name__ == '__main__':
    if sys.argv[1] == '3': theorem3()
    else: theorem2(int(sys.argv[2]))
