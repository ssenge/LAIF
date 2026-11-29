"""K1 + K33 (K_{3,3} on sides {0,4,5}, {1,2,3} plus the universal vertex 6; n = 7, m = 15) has a perfect graphic
parity network (m + n - 1 = 21 CNOTs) and no perfect cancellation ordering. Plain Python, no dependencies.
usage: python3 counterexample.py"""
from itertools import permutations
A, B, APEX = (0, 4, 5), (1, 2, 3), 6
E = {frozenset((a, b)) for a in A for b in B} | {frozenset((APEX, v)) for v in A + B}
V = range(7); adj = lambda u, v: frozenset((u, v)) in E
NET = [(0, 1), (0, 2), (0, 6), (3, 4), (0, 3), (6, 1), (6, 3), (2, 6), (0, 2), (2, 5), (3, 4),
       (6, 5), (5, 3), (1, 5), (4, 1), (6, 4), (2, 4), (2, 6), (4, 1), (1, 5), (5, 3)]   # (control, target)

def terms(net):
    rows = {v: {v} for v in V}; out = []
    for c, t in net:
        rows[t] = rows[t] ^ rows[c]; out.append(frozenset(rows[t]))
    return out, rows

def is_pco(order):
    """G is biconnected, so every G - v is connected and the condition reads: the later neighbours of every v,
    taken in the order, are consecutive pairwise adjacent"""
    pos = {v: i for i, v in enumerate(order)}
    for v in V:
        later = sorted((u for u in V if adj(u, v) and pos[u] > pos[v]), key=pos.get)
        if any(not adj(a, b) for a, b in zip(later, later[1:])): return False
    return True

def biconnected():
    for x in V:
        rest = [v for v in V if v != x]; seen = {rest[0]}; stack = [rest[0]]
        while stack:
            u = stack.pop()
            for w in rest:
                if w not in seen and adj(u, w): seen.add(w); stack.append(w)
        if len(seen) != 6: return False
    return True

if __name__ == "__main__":
    assert len(E) == 15 and biconnected()
    T, rows = terms(NET)
    assert all(rows[v] == {v} for v in V)                       # input restored
    assert E <= set(T)                                           # every edge term appears
    assert len(NET) == len(E) + 7 - 1                            # perfect: m + n - 1, the lower bound of 2509.10070
    assert not any(is_pco(p) for p in permutations(V))          # no perfect cancellation ordering
    print("K1 + K33: perfect network with %d CNOTs verified; no perfect cancellation ordering among 5040" % len(NET))
