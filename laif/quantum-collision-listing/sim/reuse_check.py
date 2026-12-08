"""Exhaustive check of the extraction step of the chained walk, for arbitrary functions.

Domain D (items), values f. A set S of size R is marked if two of its items share a value. Extraction of a marked S:
X(S) = items of S whose value occurs at least twice in S; the new classes are the values U(S) = f(X(S)); the new domain
is D' = D minus all items of D with a value in U(S). Claim: for every possible outcome (X, U), the map S -> S minus X
is a bijection from {marked S with extraction X} onto the unmarked sets of size R - |X| in D'. So a uniform
superposition over marked sets, after measuring X, is a uniform superposition over the unmarked vertices of the
Johnson graph J(D', R - |X|), the start state of the next walk. Also checks the marked fraction against
min(1, L q)/2 <= eps <= (number of colliding pairs) * q, q = R(R-1)/(|D|(|D|-1)), L = number of classes.
usage: reuse_check.py [seed]"""
import sys, random, itertools, collections
from math import comb


def check(f, D, R):
    D = sorted(D)
    by = collections.defaultdict(list)
    for x in D:
        by[f[x]].append(x)
    L = sum(1 for v in by.values() if len(v) >= 2)
    pairs = sum(comb(len(v), 2) for v in by.values())
    groups = collections.defaultdict(list)
    marked = 0; total = 0
    for S in itertools.combinations(D, R):
        total += 1
        cnt = collections.Counter(f[x] for x in S)
        X = tuple(x for x in S if cnt[f[x]] >= 2)
        if X:
            marked += 1
            groups[X].append(frozenset(S) - frozenset(X))
    for X, rest in groups.items():
        U = {f[x] for x in X}
        D2 = [x for x in D if f[x] not in U]
        target = set()
        for S2 in itertools.combinations(D2, R - len(X)):
            if len({f[x] for x in S2}) == len(S2):
                target.add(frozenset(S2))
        assert len(rest) == len(set(rest)) and set(rest) == target, (X, len(rest), len(target))
    if R >= 2:
        q = R * (R - 1) / (len(D) * (len(D) - 1))
        eps = marked / total
        assert min(1, L * q) / 2 <= eps + 1e-12 and eps <= pairs * q + 1e-12, (eps, L, q, pairs)
    return len(groups)


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    runs = outcomes = 0
    for _ in range(400):
        n = rng.randint(3, 11); vals = rng.randint(1, n)
        f = {x: rng.randrange(vals) for x in range(n)}
        for R in range(1, n + 1):
            outcomes += check(f, range(n), R); runs += 1
    print("ok", runs, "instances,", outcomes, "extraction outcomes")


if __name__ == "__main__":
    main()
