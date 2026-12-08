"""Checks for Theorem 2 (unique games: constraints x_v = pi(x_u) for permutations pi of [q]).

A walk from s carries a permutation lambda (product of the constraint permutations along it); for a start value a,
a prefix ending at v forces x_v = lambda(a) if x_s = a. The tester runs, for each a in [q], K walks from s and looks
for two prefixes of different walks that end at one variable v with lambda(a) != lambda'(a). It rejects if it finds
such a pair for every a; the union of the q pairs of prefixes is then unsatisfiable.

(a) Every rejection is checked: for each a the two prefixes are recomputed constraint by constraint, and on small
    instances an exhaustive search confirms that the union of all prefixes has no satisfying assignment.
(b) Planted satisfiable instances (pi(x_u) = x_v on every constraint, pi otherwise random) are never rejected.
(c) Far instances (random d-regular multigraphs, uniform permutations of [q], loops kept) are rejected for most seeds
    with K a small multiple of sqrt(n), for q = 3 and 4.
"""
import itertools
import math
import random

rng = random.Random(81228)


def compose(p, r):  # (p o r)(a) = p[r[a]]
    return tuple(p[r[a]] for a in range(len(r)))


def inverse(p):
    inv = [0] * len(p)
    for i, x in enumerate(p):
        inv[x] = i
    return tuple(inv)


def instance(n, d, q, planted, loops=0.0):
    P = list(itertools.permutations(range(q)))
    slots = [[None] * d for _ in range(n)]
    x = [rng.randrange(q) for _ in range(n)] if planted else None
    for i in range(d):
        pts = list(range(n))
        rng.shuffle(pts)
        for k in range(0, n - 1, 2):
            u, v = pts[k], pts[k + 1]
            if rng.random() < loops:  # a loop at u in slot i, and v keeps slot i empty
                p = rng.choice([p for p in P if not planted or p[x[u]] == x[u]])
                slots[u][i] = (u, p)
                continue
            p = rng.choice([p for p in P if not planted or p[x[u]] == x[v]])  # x_v = p(x_u)
            slots[u][i] = (v, p)
            slots[v][i] = (u, inverse(p))
    return slots, x


def walks(slots, s, K, L, q):
    d = len(slots[0])
    e = tuple(range(q))
    out = []
    for _ in range(K):
        v, lab, path = s, e, [(s, e, None)]
        for _ in range(L):
            i = rng.randrange(2 * d)
            if i < d and slots[v][i] is not None:
                u, p = slots[v][i]  # a loop keeps v and applies p
                lab = compose(p, lab)
                path.append((u, lab, (v, i)))
                v = u
        out.append(path)
    return out


def find_pair(ws, a):
    seen = {}
    for j, path in enumerate(ws):
        for k, (v, lab, _) in enumerate(path):
            b = lab[a]
            for b2, (j2, k2) in seen.get(v, {}).items():
                if b2 != b and j2 != j:
                    return (j2, k2), (j, k)
            seen.setdefault(v, {}).setdefault(b, (j, k))
    return None


def prefix_constraints(slots, ws, j, k, q):
    lab, cons = tuple(range(q)), []
    for (v, l, step) in ws[j][1:k + 1]:
        u, i = step
        w, p = slots[u][i]
        assert w == v
        lab = compose(p, lab)
        assert lab == l
        cons.append((u, w, p))
    return cons, lab


def tester(slots, s, K, L, q, check=False):
    found, allcons = [], []
    for a in range(q):
        ws = walks(slots, s, K, L, q)
        pr = find_pair(ws, a)
        if pr is None:
            return None
        (j1, k1), (j2, k2) = pr
        c1, l1 = prefix_constraints(slots, ws, j1, k1, q)
        c2, l2 = prefix_constraints(slots, ws, j2, k2, q)
        assert ws[j1][k1][0] == ws[j2][k2][0] and l1[a] != l2[a]
        allcons += c1 + c2
        found.append(a)
    return allcons


def unsat(cons, q):
    vs = sorted({c[0] for c in cons} | {c[1] for c in cons})
    for asg in itertools.product(range(q), repeat=len(vs)):
        x = dict(zip(vs, asg))
        if all(x[w] == p[x[u]] for u, w, p in cons):
            return False
    return True


def main():
    d, L = 3, 40
    for q in (3, 4):
        for _ in range(15):
            slots, x = instance(400, d, q, planted=True, loops=0.05)
            for s in rng.sample(range(400), 4):
                assert tester(slots, s, 60, L, q) is None
        for n in (500, 2000, 8000):
            slots, _ = instance(n, d, q, planted=False, loops=0.05)
            K = math.ceil(3 * math.sqrt(n))
            hits, size = 0, 0
            for s in rng.sample(range(n), 20):
                c = tester(slots, s, K, L, q)
                if c is not None:
                    hits += 1
                    size = max(size, len(c))
            print(f"q={q} n={n} K={K}: rejected {hits}/20 seeds, certificates up to {size} constraints")
            assert hits >= 15
        done = 0
        while done < 20:
            slots, _ = instance(10, d, q, planted=False, loops=0.05)
            c = tester(slots, 0, 6, 3, q)
            if c is not None and len({a for t in c for a in t[:2]}) <= 6:
                assert unsat(c, q)
                done += 1
        print(f"q={q}: 20 small certificates unsatisfiable by exhaustive search; planted instances never rejected")


if __name__ == "__main__":
    main()
