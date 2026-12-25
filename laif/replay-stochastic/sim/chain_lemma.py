"""Exact check of the ordering lemma on finite intersection-closed classes.

Lemma: let S be a k-set inside some target f* of the class.  The fraction of orders of S in which every
point lies outside the closure of its predecessors is at most prod_{j=1..k} min(1, d/j), d = VC dim.
Classes are random intersection-closed families; everything is exact (Fractions, all permutations).
The condition S inside f* is needed: the class {{}, {1}, ..., {n}} violates the bound without it.
"""
import itertools, random
from fractions import Fraction
from math import prod


def close(fam):
    fam = set(fam)
    while True:
        new = {a & b for a in fam for b in fam} - fam
        if not new:
            return fam
        fam |= new


def vc(fam, n):
    best = 0
    for r in range(1, n + 1):
        if any(len({h & frozenset(c) for h in fam}) == 2 ** r for c in itertools.combinations(range(n), r)):
            best = r
        else:
            break
    return best


def clos(fam, ys):
    out = None
    for h in fam:
        if ys <= h:
            out = h if out is None else out & h
    return out


rng, tight, seen = random.Random(3), 0, 0
n = 6
for _ in range(150):
    gens = [frozenset(i for i in range(n) if rng.random() < rng.choice((.4, .6, .8))) for _ in range(rng.randint(2, 9))]
    fam = close(gens)
    d = vc(fam, n)
    cache = {frozenset(s): clos(fam, frozenset(s)) for r in range(n + 1) for s in itertools.combinations(range(n), r)}
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            if not any(set(S) <= h for h in fam):
                continue
            good = sum(all(p[i] not in cache[frozenset(p[:i])] for i in range(k)) for p in itertools.permutations(S))
            total = prod(range(1, k + 1))
            bound = prod((min(Fraction(1), Fraction(d, j)) for j in range(1, k + 1)), start=Fraction(1))
            assert Fraction(good, total) <= bound, (fam, S, d)
            seen += 1
            tight += 0 < k and k > d > 0 and Fraction(good, total) == bound
assert tight > 0            # equality occurs beyond the trivial range k <= d
print("checked", seen, "sets, tight with k > d:", tight)

# singletons and the empty set: VC dimension 1, but both orders of {0, 1} are free (closure undefined)
single = close([frozenset({i}) for i in range(n)])
assert vc(single, n) == 1 and clos(single, frozenset({0, 1})) is None
assert 1 not in clos(single, frozenset({0})) and 0 not in clos(single, frozenset({1}))
