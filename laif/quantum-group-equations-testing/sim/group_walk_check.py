"""Checks for Theorem 7 (equations x_v = g x_u over a finite group).

The labelled walk tester: K lazy walks of length L from a seed s, each step picks a uniform slot of [2d] and
moves along the constraint in it (a slot beyond d, an empty slot or a loop keeps the walk in place); the label
lambda of a prefix is the product of the constraint labels, so any satisfying assignment has x_v = lambda x_s.
The tester rejects if two prefixes of different walks reach one vertex with different labels.

(a) Certificates: every rejection yields two paths whose constraints, checked one by one, force
    lambda x_s = lambda' x_s with lambda != lambda', and a brute-force check over Gamma^n (small n) confirms the
    constraint set is unsatisfiable.
(b) Satisfiable instances (planted assignment, random labels consistent with it) are never rejected.
(c) Far instances (random d-regular multigraphs with uniform labels) are rejected for most seeds with K a small
    multiple of sqrt(n), for Gamma = Z_3, Z_5 and the non-Abelian S_3.
"""
import itertools
import math
import random

rng = random.Random(81227)


# groups as (elements, mul, inv, identity)
def cyclic(q):
    return list(range(q)), (lambda a, b: (a + b) % q), (lambda a: (-a) % q), 0


def s3():
    el = list(itertools.permutations(range(3)))
    return el, (lambda a, b: tuple(a[b[i]] for i in range(3))), \
        (lambda a: tuple(sorted(range(3), key=lambda i: a[i]))), (0, 1, 2)


def instance(n, d, group, planted):
    """Union of d random perfect matchings; constraint x_v = g x_u stored at both ends (g^-1 seen from v)."""
    el, mul, inv, e = group
    slots = [[None] * d for _ in range(n)]
    x = [rng.choice(el) for _ in range(n)] if planted else None
    for i in range(d):
        pts = list(range(n))
        rng.shuffle(pts)
        for a in range(0, n - 1, 2):
            u, v = pts[a], pts[a + 1]
            g = mul(x[v], inv(x[u])) if planted else rng.choice(el)  # x_v = g x_u
            slots[u][i] = (v, g)
            slots[v][i] = (u, inv(g))
    return slots, x


def walks(slots, s, K, L, group):
    el, mul, inv, e = group
    d = len(slots[0])
    out = []
    for _ in range(K):
        v, lab, path = s, e, [(s, e, None)]
        for _ in range(L):
            i = rng.randrange(2 * d)
            if i < d and slots[v][i] is not None and slots[v][i][0] != v:
                u, g = slots[v][i]
                lab = mul(g, lab)
                path.append((u, lab, (v, i)))
                v = u
        out.append(path)
    return out


def find_pair(ws):
    seen = {}
    for j, p in enumerate(ws):
        for k, (v, lab, _) in enumerate(p):
            for lab2, (j2, k2) in seen.get(v, {}).items():
                if lab2 != lab and j2 != j:
                    return (j2, k2), (j, k)
            seen.setdefault(v, {}).setdefault(lab, (j, k))
    return None


def check_certificate(slots, ws, pair, group, brute=False):
    el, mul, inv, e = group
    cons = []
    labs = []
    for j, k in pair:
        lab = e
        for (v, l, step) in ws[j][1:k + 1]:
            u, i = step
            w, g = slots[u][i]
            assert w == v
            lab = mul(g, lab)
            assert lab == l
            cons.append((u, w, g))
        labs.append(lab)
    assert ws[pair[0][0]][pair[0][1]][0] == ws[pair[1][0]][pair[1][1]][0] and labs[0] != labs[1]
    if brute:
        vs = sorted({a for c in cons for a in c[:2]})
        assert len(vs) <= 7
        for asg in itertools.product(el, repeat=len(vs)):
            x = dict(zip(vs, asg))
            assert not all(x[w] == mul(g, x[u]) for u, w, g in cons)
    return len(cons)


def main():
    groups = {"Z3": cyclic(3), "Z5": cyclic(5), "S3": s3()}
    d, L = 3, 40
    for name, G in groups.items():
        # (b) satisfiable
        for _ in range(20):
            slots, x = instance(400, d, G, planted=True)
            for s in rng.sample(range(400), 5):
                assert find_pair(walks(slots, s, 60, L, G)) is None
        # (c) far: random labels; rejection rate over seeds with K = c sqrt(n)
        for n in (500, 2000, 8000):
            slots, _ = instance(n, d, G, planted=False)
            K = math.ceil(3 * math.sqrt(n))
            hits, ncons = 0, []
            for s in rng.sample(range(n), 30):
                ws = walks(slots, s, K, L, G)
                pr = find_pair(ws)
                if pr:
                    hits += 1
                    ncons.append(check_certificate(slots, ws, pr, G))
            print(f"{name} n={n} K={K}: rejected {hits}/30 seeds, certificate sizes up to {max(ncons, default=0)}")
            assert hits >= 20
        # (a) small instances: brute-force unsatisfiability of short certificates
        done = 0
        while done < 30:
            slots, _ = instance(12, d, G, planted=False)
            ws = walks(slots, 0, 8, 3, G)
            pr = find_pair(ws)
            if pr:
                vs = {ws[j][k2][0] for j, k in pr for k2 in range(k + 1)}
                if len(vs) <= 7:
                    check_certificate(slots, ws, pr, G, brute=True)
                    done += 1
        print(f"{name}: 30 short certificates unsatisfiable by brute force; satisfiable instances never rejected")


if __name__ == "__main__":
    main()
