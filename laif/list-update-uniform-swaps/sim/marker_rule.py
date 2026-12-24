"""Marker rule for list update with uniform swap cost, ratio R = 2 + 2cos(2 pi/7).
1. Pair table: every reachable state of two items and their markers, both inequalities exactly in Q(u), u^3 + u^2 - 2u - 1 = 0.
2. The rule on real lists: cost <= R * (sum of pair optima) after every request."""
import math, random
from fractions import Fraction as F

class Q:                                   # a + b u + c u^2
    def __init__(s, a=0, b=0, c=0): s.v = (F(a), F(b), F(c))
    def __add__(s, o): return Q(*[x + y for x, y in zip(s.v, Q.of(o).v)])
    def __sub__(s, o): return Q(*[x - y for x, y in zip(s.v, Q.of(o).v)])
    def __mul__(s, o):
        d = [F(0)] * 5
        for i, x in enumerate(s.v):
            for j, y in enumerate(Q.of(o).v): d[i + j] += x * y
        for k in (4, 3): d[k-1] -= d[k]; d[k-2] += 2 * d[k]; d[k-3] += d[k]     # u^3 = 1 + 2u - u^2
        return Q(*d[:3])
    of = staticmethod(lambda o: o if isinstance(o, Q) else Q(o))
    def sign(s):                           # exact: interval for the root u in (1.2, 1.3)
        if not any(s.v): return 0
        lo, hi = F(12, 10), F(13, 10)
        while True:
            a, b, c = s.v
            l = a + min(b*lo, b*hi) + min(c*lo*lo, c*hi*hi); h = a + max(b*lo, b*hi) + max(c*lo*lo, c*hi*hi)
            if l > 0: return 1
            if h < 0: return -1
            m = (lo + hi) / 2
            if m**3 + m**2 - 2*m - 1 > 0: hi = m
            else: lo = m
u = Q(0, 1); p = u*u + u - 2; g = u + 1; R = u + 2
assert (p*u - 1).sign() == 0

def act(L, z, move):                       # L: tokens (item, 1) and marker (item, 0)
    L = list(L)
    if move: L.remove((z, 1)); L.insert(L.index((z, 0)), (z, 1))
    L.remove((z, 0)); return tuple([(z, 0)] + L)

def pairs():
    # state (order of four tokens with the front item named f, preference 1/0/-1 for the list order)
    s0 = ((('f', 0), ('f', 1), ('b', 0), ('b', 1)), 1); phi = {}; todo = [s0]; seen = {s0}
    def name(L, d):
        it = [t[0] for t in L if t[1]]
        return (L, d) if it[0] == 'f' else (tuple(({'f': 'b', 'b': 'f'}[a], k) for a, k in L), -d)
    def pot(s):
        L, d = s; i = L.index
        kind = 'n' if i(('b', 0)) < i(('f', 0)) else 'o' if i(('b', 0)) < i(('f', 1)) else 'd'
        return {('d', 1): Q(0), ('o', 1): g, ('n', 0): g, ('n', -1): g, ('o', 0): g + 1 + p}[kind, d]
    while todo:
        s = todo.pop(); L, d = s
        for z in 'fb':
            e = 1 if z == 'f' else -1; inc = int(d == -e); d2 = max(-1, min(1, d + e)); val = []
            for move in (0, 1):
                L2 = act(L, z, move); t = name(L2, d2); swapped = [a for a, k in L if k] != [a for a, k in L2 if k]
                if t not in seen: seen.add(t); todo.append(t)
                val.append(pot(t) - pot(s) - R*inc + (int(z == 'b') + int(swapped)))
            if z == 'f': assert val[0].sign() <= 0 and val[1].sign() <= 0
            else: assert ((Q(1) - p)*val[0] + p*val[1]).sign() <= 0
    assert len(seen) == 5; print('pair table: 5 states, all inequalities hold exactly')

def play(n, word, U=2*math.cos(2*math.pi/7)):
    P = 1/U; L = [t for x in range(n) for t in ((x, 0), (x, 1))]; d = {(x, y): 1 if x < y else -1 for x in range(n) for y in range(n) if x != y}
    cost = opt = 0
    for r in word:
        items = [a for a, k in L if k]; z = items[-1] if r is None else r; i = L.index; N = A = B = 0
        for y in items[:items.index(z)]:
            if i((z, 0)) < i((y, 0)): N += 1
            elif i((z, 0)) < i((y, 1)):
                if d[y, z] == 1: A += 1
                else: assert d[y, z] == 0; B += 1
        for y in range(n):
            if y != z: opt += d[y, z] == 1; d[z, y] = min(1, d[z, y] + 1); d[y, z] = -d[z, y]
        L = list(act(L, z, U*N >= (2 + P)*A + B)); new = [a for a, k in L if k]
        cost += 2*items.index(z) - new.index(z); assert cost <= (2 + U)*opt + 1e-9
    return cost, opt

if __name__ == '__main__':
    pairs(); rng = random.Random(1)
    for _ in range(400):
        n = rng.randint(2, 20); q = rng.random(); play(n, [None if rng.random() < q else rng.randrange(n) for _ in range(200)])
    print('400 random runs, n <= 20: bound holds after every request')
