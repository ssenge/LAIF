# Types, level functions, potential and steps of PROOF.md sections 3 to 5.
# A type is a tuple (name, hole1, hole2, other parameters...). An offline state is a dict {page: 'c' | 'd' | 'n'} with two pages.
from itertools import combinations
fs = frozenset

def phi(t, k):
    n = t[0]
    if n == 'D': return 1
    if n == 'K': return 2 * len(t[3]) - 2
    if n == 'S': return 2 * len(t[3]) - (t[4] != t[3])
    if n in ('P', 'N'): return 2 * k + 3
    if n == 'Pp': return 2 * k + 2
    if n == 'T': return 2 * len(t[3])
    if n in ('R', 'W'): return 2 * len(t[3]) + 1
    return {'E': 3, 'Y': 5, 'Z': 3}[n]

def lev(t, X):
    n, a, b = t[:3]
    A, B = X.get(a), X.get(b)
    clean = 'c' in X.values()
    nonclean = lambda L: any(p in L and X[p] != 'c' for p in X)
    other = lambda p: next(q for q in X if q != p)
    if n == 'D':
        if A == 'd' and B == 'd': return 0
        if A == 'c' and B == 'c': return 3
        return 2 if clean else 1
    if n == 'K':
        Q = t[3]
        if len(Q) == 2:                      # a older, b younger
            if A == 'd' and B == 'd': return 0
            if A == 'c' and B == 'c': return 3
            if A == 'd' and B == 'c': return 2
        elif all(p in Q for p in X) and not clean: return 0
        return 1 if nonclean(Q) else 2
    if n == 'S':
        L, L0 = t[3], t[4]
        if not A: return 1 if nonclean(L) else 2
        z = other(a)
        if A == 'd':
            if z in L and X[z] != 'c': return 0
            return 2 if L == fs([b]) and z == b else 1
        if L == fs([b]) and B == 'c': return 3
        return 2 if X[z] == 'c' or z not in L0 else 1
    if n in ('P', 'Pp'):
        if B != 'c' and 'd' in X.values():
            return 1 if n == 'Pp' and B == 'd' and t[3] in X else 0
        return 2 if A == 'c' and B == 'c' else 1
    if n == 'T':
        L, ls, s = t[3:]
        if not A: return 1 if nonclean(L) else 2
        z = other(a)
        if A == 'd':
            if z in L and X[z] != 'c': return 0
            return 2 if L == fs([ls]) and z == ls else 1
        return 2 if z == ls or X[z] == 'c' or (z not in L and z != s) else 1
    if n == 'R':
        L, s = t[3:]
        if A == 'd' and other(a) in L and X[other(a)] != 'c': return 0
        return 0 if A == 'c' and s in X else 1
    if n == 'N':
        m, s = t[3:]
        if A == 'd' and B != 'c': return 0
        if B == 'd' and m not in X: return 0
        if m in X and s in X: return 0
        return 2 if A == 'c' and B == 'c' else 1
    if n == 'W':
        L, p, s = t[3:]
        if A == 'd' and other(a) in L and X[other(a)] != 'c': return 0
        if p in X and s in X: return 0
        return 1 if nonclean(L | {a, p}) else 2
    if n == 'E':
        if A == 'd' and t[3] in X: return 0
        return 2 if A == 'c' else 1
    if n == 'Y':
        y, m = t[3:]
        if (A == 'd' and (y in X or B == 'd')) or (B == 'd' and m in X): return 0
        if (A == 'c' and (y in X or B == 'c')) or (B == 'c' and m in X): return 2
        return 1
    if n == 'Z':
        r, u = t[3:]
        if A == 'd' and B == 'd': return 0
        if B == 'c' or (A == 'c' and (B or u in X)) or (r in X and u in X): return 2
        return 1

def steps(t, e, V):
    """all moves that the text allows when hole e expires: (new type, [(fetch, evict), ...], increase of B)"""
    k, n, a, b = len(V) - 2, t[0], t[1], t[2]
    o = b if e == a else a
    rest = sorted(V - {a, b})
    if n == 'F':                             # control: FIFO, t[3] = queue
        q = t[3]; yield ('F', o, q[0], q[1:] + (e,)), [(e, q[0])], 0
    elif n == 'D':
        for x in rest: yield ('K', o, x, V - {e}), [(e, x)], 1
    elif n == 'K':
        Q = t[3]
        if len(Q) >= 3:
            for x in sorted(Q - {a, b}): yield ('K', o, x, Q - {e}), [(e, x)], 0
        elif e == b:
            for y in rest: yield ('S', a, y, V - {a, b}, V - {a, b}), [(b, y)], 1
        else:
            for y in rest: yield ('S', b, y, V - {b}, V - {a, b}), [(a, y)], 1
    elif n == 'S':
        s, l, L, L0 = t[1:]
        if e == l and len(L) >= 2:
            M = L - {l}
            for x in sorted(M):
                if L0 != L and len(M) >= 2 and not (M - {x}) - L0: continue
                yield ('S', s, x, M, L0 - {l}), [(l, x)], 0
        elif e == l:
            for x in rest: yield ('S', s, x, V - {s, l}, V - {s, l}), [(l, x)], 1
        elif len(L) == 1:
            for x in rest: yield ('S', l, x, V - {l} if l in L0 else V - {l, s}, V - {l, s}), [(s, x)], 1
        elif len(L) >= 3:
            for x, y in combinations(rest, 2): yield ('K', x, y, V), [(s, x), (l, y)], 1
        else:
            m, = L - {l}
            if L0 == L: yield ('P', l, m), [(s, m)], 1
            else:
                assert m not in L0
                yield ('Pp', l, m, s), [(s, m)], 1
    elif n in ('P', 'Pp'):
        l, m = a, b
        if e == m:
            for y in rest: yield ('S', l, y, V - {l, m}, V - {l, m}), [(m, y)], 0
        elif n == 'P':
            for y in rest: yield ('S', m, y, V - {m}, V - {l, m}), [(l, y)], 0
        else:
            s = t[3]
            for y in rest:
                if y != s: yield ('T', m, y, V - {m, s}, l, s), [(l, y)], 0
    elif n == 'T':
        m, y, L, ls, s = t[1:]
        if e == y and len(L) >= 2:
            M = L - {y}
            for x in sorted(M):
                if len(M) == 1 or x != ls: yield ('T', m, x, M, ls, s), [(y, x)], 0
        elif e == y:
            for x in rest:
                if x != s: yield ('R', m, x, V - {m, ls}, s), [(ls, x)], 1
        elif len(L) >= 3:
            for x, z in combinations(rest, 2): yield ('K', x, z, V), [(m, x), (y, z)], 1
        elif len(L) == 1:
            for x in rest:
                if x != s: yield ('W', ls, x, V - {ls, m}, m, s), [(m, x)], 1
        else: yield ('N', y, ls, m, s), [(m, ls)], 1
    elif n == 'R':
        m, x, L, s = t[1:]
        if e == m: yield ('E', s, x, m), [(m, s)], 0
        elif len(L) >= 3:
            for z in sorted(L - {x, s}): yield ('R', m, z, L - {x}, s), [(x, z)], 0
        else: yield ('D', m, s), [(m, s), (x, m)], 0
    elif n == 'N':
        y, q, m, s = t[1:]
        if k >= 3:
            for x in rest:
                if x in (m, s): continue
                if e == y: yield ('W', q, x, V - {q, m}, m, s), [(y, x)], 0
                else: yield ('W', y, x, V - {y, q}, m, s), [(q, x)], 0
        elif e == q: yield ('K', y, s, fs([y, m, s])), [(q, s)], 0
        else: yield ('Y', q, s, y, m), [(y, s)], 0
    elif n == 'W':
        c, x, L, p, s = t[1:]
        M = L - {x}
        if e == c: yield ('E', s, x, p), [(c, s)], 0
        elif p not in L and len(L) == 2: yield ('S', s, c, fs([c, p]), fs()), [(x, s)], 0
        elif p in L and len(L) == 3: yield ('K', c, p, fs([c, p, s])), [(x, p)], 0
        else:
            for z in sorted(M - {s, p}): yield ('W', c, z, M, p, s), [(x, z)], 0
    elif n == 'E':
        s, x, p = t[1:]
        if e == x: yield ('D', s, p), [(x, p)], 0
        else:
            for y, z in combinations(rest, 2): yield ('K', y, z, V - {s}), [(s, y), (x, z)], 1
    elif n == 'Y':
        y, m = t[3:]
        if e == b: yield ('Z', a, y, m, b), [(b, y)], 0
        else: yield ('Z', b, m, y, a), [(a, m)], 0
    elif n == 'Z':
        r, u = t[3:]
        yield ('Pp', o, r, u), [(e, r)], 1

def valid(t, V):
    """side conditions of the table"""
    n, a, b = t[:3]
    if a == b: return False
    if n == 'K': return a in t[3] and b in t[3]
    if n == 'S':
        L, L0 = t[3:]
        return a not in L and b in L and L0 <= L and (L0 == L or len(L) == 1 or bool((L - {b}) - L0))
    if n == 'T':
        L, ls, s = t[3:]
        return b in L and a not in L and s not in L and s != a and ls in L and (len(L) == 1 or b != ls)
    if n == 'R': return t[4] in t[3] and len(t[3]) >= 2 and a not in t[3] and b in t[3] and b != t[4]
    if n == 'W':
        L, p, s = t[3:]
        return s in L and len(L) >= 2 and a not in L and b in L and b != s and p not in (a, s) and (p not in L or (len(L) >= 3 and b != p))
    if n in ('Pp', 'E', 'N', 'Y', 'Z'): return len(set(t[1:])) == len(t) - 1
    return True

def online(H, X, swaps):
    """hole set and statuses after the online moves"""
    H, X = set(H), dict(X)
    for f, x in swaps:
        assert f in H and x not in H and f != x
        H.remove(f); H.add(x)
        if f in X: X[f] = 'n'
        if x in X: X[x] = 'd'
    return H, X

def roles(t, p):
    return tuple(p in q if isinstance(q, fs) else q.index(p) if isinstance(q, tuple) and p in q else -1 if isinstance(q, tuple) else p == q for q in t[1:])

def rename(t, m):
    return (t[0],) + tuple(fs(m[p] for p in q) if isinstance(q, fs) else tuple(m[p] for p in q) if isinstance(q, tuple) else m[q] for q in t[1:])
