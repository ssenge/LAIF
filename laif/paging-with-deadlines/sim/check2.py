"""Check of Lemma 4 (PROOF.md, Section 6) by enumeration: every situation, every set T, n = 4..7 pages. Usage: check2.py"""
import random
from itertools import combinations
f = frozenset

def situation(name, *a):                                   # list of (kind, C, e)
    s = {'F': lambda: [('n', f(), 0)], 'H': lambda c: [('h', f([c]), 0), ('n', f(), -1)], 'N': lambda p, z: [('n', f([p]), 0), ('h', f([z]), -1)],
         'Q': lambda p, a: [('h', f([p]), 0), ('n', f([a]), -1)], 'M': lambda p: [('n', f([p]), 1)], 'K': lambda p: [('h', f([p]), 1)]}
    return dict(((k, C), e) for k, C, e in s[name](*a))

def step(states, A, u, T, n):
    """best e for every (kind, C) after the step; rules (add), (hold), (skip), (use)"""
    new = {}
    holes = [p for p in range(n) if p != A]
    for (kind, C), e in states.items():
        opts = []
        if kind == 'n':
            for r in range(3):
                for X in combinations([p for p in holes if p not in C and p != u], r):
                    if u not in C: D = C | f(X); opts += [('h', D, e), ('n', D, e - 1)]
        elif u in C: opts.append(('n', C - {u} | {A}, e))
        for k, D, v in opts:
            v += sum(-1 if p in D else 1 for p in T); D = D - f(T)
            new[(k, D)] = max(v, new.get((k, D), -99))
    return new

def choice(name, a, A, n): return {'F': lambda: min(p for p in range(n) if p != A), 'H': lambda c: c, 'N': lambda p, z: z, 'Q': lambda p, a: p,
                                   'M': lambda p: min(q for q in range(n) if q not in (A, p)), 'K': lambda p: p}[name](*a)
def holds(new, sit): return all(new.get(key, -99) >= e for key, e in sit.items())
def find(new, A, n):                                       # a situation that holds, with ALG at page A
    H = [p for p in range(n) if p != A]
    cand = [('F',)] + [(x, p) for x in 'HMK' for p in H] + [(x, p, q) for x in 'NQ' for p in H for q in H if p != q]
    return [c for c in cand if holds(new, situation(*c))]

for n in range(4, 8):
    A = 0; H = range(1, n); cnt = 0
    for sit in [('F',)] + [(x, p) for x in 'HMK' for p in H] + [(x, p, q) for x in 'NQ' for p in H for q in H if p != q]:
        u = choice(sit[0], sit[1:], A, n)
        for t in range(n - 1):
            for T in combinations([p for p in H if p != u], t):
                assert find(step(situation(*sit), A, u, T, n), u, n), (n, sit, T); cnt += 1
    print(f'n = {n}: {cnt} cases, a situation holds again in every case')
# n = 3 must fail somewhere (the value for three pages is 5/3)
A, n = 0, 3
bad = [(s, T) for s in [('F',), ('H', 1), ('M', 1), ('K', 1), ('N', 1, 2), ('Q', 1, 2)] for u in [choice(s[0], s[1:], A, n)]
       for t in range(2) for T in combinations([p for p in (1, 2) if p != u], t) if not find(step(situation(*s), A, u, T, n), u, n)]
assert bad; print('n = 3: fails as expected in', bad)
