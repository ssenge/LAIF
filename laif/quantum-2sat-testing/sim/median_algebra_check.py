"""Checks for the median-algebra form of Corollary 7 (half-space encoding into 2SAT).

A finite median algebra (D, m) with 3 <= q <= 8 is generated as the majority closure of random points of a
cube {0,1}^w, relabelled 0..q-1, with m given by its table; nothing below uses the cube coordinates again.
(a) The half-spaces of (D, m) (H and D minus H both convex) give e : D -> {0,1}^b, one bit per
    complementary pair. e is injective, e(m(x, y, z)) = maj(e(x), e(y), e(z)), and b <= q - 1.
(b) For random relations R of arity k <= 3 closed under m, the clauses on at most two coordinates implied
    by e(R) define exactly e(R); the same holds for e(D).
(c) Distance: on random instances, the exact distances satisfy tau(I) <= d * tau(F_I), with the domain
    clauses of e(D) on every block, and I is satisfiable if and only if F_I is.
(d) The star with centre 0 and three leaves (m = majority, or the centre if x, y, z are distinct) gives
    a template closed under m that has the median of no total order on D as a polymorphism.
"""
import itertools
import random

import numpy as np

rng = random.Random(9122027)


def maj(a, b, c):
    return tuple(int(x + y + z >= 2) for x, y, z in zip(a, b, c))


def random_algebra(qmin=3, qmax=8):
    while True:
        w = rng.randint(2, 5)
        P = {tuple(rng.randint(0, 1) for _ in range(w)) for _ in range(rng.randint(3, 5))}
        while True:
            new = {maj(a, b, c) for a in P for b in P for c in P} - P
            if not new:
                break
            P |= new
        if qmin <= len(P) <= qmax:
            break
    pts = sorted(P)
    rng.shuffle(pts)
    idx = {p: i for i, p in enumerate(pts)}
    q = len(pts)
    M = [[[idx[maj(pts[x], pts[y], pts[z])] for z in range(q)] for y in range(q)] for x in range(q)]
    return q, M


def halfspace_encoding(q, M):
    def convex(H):
        return all(M[a][b][c] in H for a in H for b in H for c in range(q))
    sides = []
    for mask in range(1, 2 ** q - 1):
        H = {x for x in range(q) if mask >> x & 1}
        if 0 not in H and convex(H) and convex(set(range(q)) - H):
            sides.append(H)
    return [tuple(int(x in H) for H in sides) for x in range(q)]


def closure(T, k, M):
    R = set(T)
    while True:
        new = {tuple(M[a[i]][b[i]][c[i]] for i in range(k)) for a in R for b in R for c in R} - R
        if not new:
            return R
        R |= new


def clauses_of(ER, width):
    return [(i, j, {(t[i], t[j]) for t in ER}) for i, j in itertools.combinations_with_replacement(range(width), 2)]


def defined_by_2cnf(ER, width):
    cl = clauses_of(ER, width)
    sols = {t for t in itertools.product((0, 1), repeat=width) if all((t[i], t[j]) in al for i, j, al in cl)}
    return sols == set(ER)


def check_ab(algebras=60, rels=8):
    nrel = 0
    for _ in range(algebras):
        q, M = random_algebra()
        e = halfspace_encoding(q, M)
        b = len(e[0])
        assert len(set(e)) == q and b <= q - 1
        for x, y, z in itertools.product(range(q), repeat=3):
            assert e[M[x][y][z]] == maj(e[x], e[y], e[z])
        assert defined_by_2cnf(set(e), b)
        for _ in range(rels):
            k = rng.choice([1, 2, 2, 3]) if b <= 3 else rng.choice([1, 2])
            R = closure([tuple(rng.randrange(q) for _ in range(k)) for _ in range(rng.randint(1, 4))], k, M)
            assert defined_by_2cnf({sum((e[x] for x in r), ()) for r in R}, k * b)
            nrel += 1
    return algebras, nrel


def check_c(trials=40, n=4, d=3):
    worst, done = 0.0, 0
    while done < trials:
        q, M = random_algebra(3, 6)
        e = halfspace_encoding(q, M)
        b = len(e[0])
        if n * b > 16:
            continue
        cons, deg = [], [0] * n
        for _ in range(3 * n):
            k = rng.choice([2, 2, 3])
            scope = tuple(rng.choice(range(n)) for _ in range(k))
            if all(deg[v] < d for v in set(scope)):
                T = [tuple(rng.randrange(q) for _ in range(k)) for _ in range(rng.randint(1, 3))]
                cons.append((closure(T, k, M), scope))
                for v in set(scope):
                    deg[v] += 1
        clauses = set()
        for v in range(n):
            for i, j, al in clauses_of(set(e), b):
                if len(al) < 4:
                    clauses.add(((v, i), (v, j), frozenset(al)))
        for R, scope in cons:
            ER = {sum((e[x] for x in r), ()) for r in R}
            names = [(v, s) for v in scope for s in range(b)]
            for i, j, al in clauses_of(ER, len(names)):
                if len(al) < 4:
                    clauses.add((names[i], names[j], frozenset(al)))
        tau_I = min(sum(1 for R, sc in cons if tuple(x[v] for v in sc) not in R)
                    for x in itertools.product(range(q), repeat=n))
        col = {(v, s): v * b + s for v in range(n) for s in range(b)}
        T = (np.arange(2 ** (n * b))[:, None] >> np.arange(n * b)[None, :]) & 1
        viol = np.zeros(len(T), dtype=np.int32)
        for u, w, al in clauses:
            pair = T[:, col[u]] * 2 + T[:, col[w]]
            viol += ~np.isin(pair, [2 * x + y for x, y in al])
        tau_F = int(viol.min())
        assert tau_I <= d * tau_F and (tau_I == 0) == (tau_F == 0), (tau_I, tau_F)
        if tau_F:
            worst = max(worst, tau_I / tau_F)
        done += 1
    return worst


def check_d():
    q = 4
    M = [[[0] * q for _ in range(q)] for _ in range(q)]
    for x, y, z in itertools.product(range(q), repeat=3):
        M[x][y][z] = y if y == z else x if x in (y, z) else 0
    e = halfspace_encoding(q, M)
    assert len(set(e)) == q and all(e[M[x][y][z]] == maj(e[x], e[y], e[z])
                                    for x, y, z in itertools.product(range(q), repeat=3))
    gamma = [closure([tuple(rng.randrange(q) for _ in range(2)) for _ in range(3)], 2, M) for _ in range(200)]
    for order in itertools.permutations(range(q)):
        pos = {v: i for i, v in enumerate(order)}
        med = lambda a, b, c: sorted((a, b, c), key=pos.get)[1]
        assert any(any(tuple(med(r[i], s[i], t[i]) for i in range(2)) not in R
                       for r in R for s in R for t in R) for R in gamma), order


def main():
    a, r = check_ab()
    print(f"(a) {a} random median algebras: the half-space encoding is an injective median homomorphism, b <= q - 1")
    print(f"(b) {r} random m-closed relations and every e(D): the implied 2-clauses define exactly e(R)")
    print(f"(c) exact distances: tau(I) <= d * tau(F_I) and equal satisfiability (largest ratio {check_c():.2f})")
    check_d()
    print("(d) star K_{1,3}: an m-closed template with no total-order median polymorphism")


if __name__ == "__main__":
    main()
