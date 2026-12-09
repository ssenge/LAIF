"""Checks for Corollary 7 (templates with a median polymorphism, order encoding into 2SAT).

For a total order 0 < 1 < ... < q-1 on D, the order encoding is e(x) = ([x >= 1], ..., [x >= q-1]).
(a) e(med(x, y, z)) = maj(e(x), e(y), e(z)) coordinatewise, for all x, y, z in D.
(b) For random relations R of arity k <= 3 closed under the median (the median closure of random tuples),
    the set of t in {0,1}^{k(q-1)} that satisfy every 2-clause (and unit clause) implied by e(R) on two
    coordinates is exactly e(R).
(c) The examples of the text are closed under the median: the two-fan relations
    {(a, b) in A x B : a = a0 or b = b0}, and x_u - x_v <= c.
(d) Distance: on random instances, decoding any assignment of the encoded formula gives an assignment of the
    instance with at most d times as many violated constraints as violated clauses.
"""
import itertools
import random

rng = random.Random(9122026)


def med(*v):
    return sorted(v)[1]


def enc(x, q):
    return tuple(int(x >= a) for a in range(1, q))


def closure(T, k):
    R = set(T)
    while True:
        new = {tuple(med(a[i], b[i], c[i]) for i in range(k)) for a in R for b in R for c in R} - R
        if not new:
            return R
        R |= new


def clauses_of(ER, width):
    """All clauses on at most two coordinates implied by the Boolean relation ER (as allowed-pattern sets)."""
    cl = []
    for i, j in itertools.combinations_with_replacement(range(width), 2):
        allowed = {(t[i], t[j]) for t in ER}
        cl.append((i, j, allowed))
    return cl


def sat(t, cl):
    return all((t[i], t[j]) in allowed for i, j, allowed in cl)


def check_b(trials=300):
    for _ in range(trials):
        q, k = rng.choice([(3, 2), (4, 2), (3, 3), (5, 2)])
        T = [tuple(rng.randrange(q) for _ in range(k)) for _ in range(rng.randint(1, 4))]
        R = closure(T, k)
        assert all(tuple(med(a[i], b[i], c[i]) for i in range(k)) in R for a in R for b in R for c in R)
        ER = {sum((enc(x, q) for x in r), ()) for r in R}
        w = k * (q - 1)
        cl = clauses_of(ER, w)
        sols = {t for t in itertools.product((0, 1), repeat=w) if sat(t, cl)}
        assert sols == ER, (q, k, R)
    return trials


def check_c():
    for q in (3, 4, 5):
        D = range(q)
        for A in itertools.chain.from_iterable(itertools.combinations(D, r) for r in range(1, q + 1)):
            for B in [tuple(D), tuple(D[:2])]:
                for a0, b0 in itertools.product(D, D):
                    R = {(a, b) for a in A for b in B if a == a0 or b == b0}
                    assert closure(R, 2) == R if R else True
        for c in range(-q, q):
            R = {(a, b) for a in D for b in D if a - b <= c}
            assert not R or closure(R, 2) == R


def check_d(trials=200):
    worst = 0.0
    for _ in range(trials):
        q, n, d = 3, 8, 3
        rels = []
        for _ in range(3):
            T = [tuple(rng.randrange(q) for _ in range(2)) for _ in range(2)]
            rels.append(closure(T, 2))
        cons = []
        deg = [0] * n
        for _ in range(n):
            u, v = rng.sample(range(n), 2)
            if deg[u] < d and deg[v] < d:
                cons.append((rng.choice(rels), (u, v)))
                deg[u] += 1
                deg[v] += 1
        # encoded clauses: chain clauses per variable, and the implied 2-clauses of each constraint
        clause_set = {}
        for v in range(n):
            for a in range(q - 2):
                clause_set.setdefault((('t', v, a + 1), ('t', v, a), frozenset({(0, 0), (0, 1), (1, 1)})), set())
        for idx, (R, (u, v)) in enumerate(cons):
            ER = {enc(r[0], q) + enc(r[1], q) for r in R}
            names = [('t', u, a) for a in range(q - 1)] + [('t', v, a) for a in range(q - 1)]
            for i, j, allowed in clauses_of(ER, 2 * (q - 1)):
                if len(allowed) < 4:
                    clause_set.setdefault((names[i], names[j], frozenset(allowed)), set()).add(idx)
        for _ in range(20):
            t = {('t', v, a): rng.randrange(2) for v in range(n) for a in range(q - 1)}
            viol = [c for c in clause_set if (t[c[0]], t[c[1]]) not in c[2]]
            x = []
            for v in range(n):
                blk = [t[('t', v, a)] for a in range(q - 1)]
                x.append(sum(blk) if all(blk[a] >= blk[a + 1] for a in range(q - 2)) else 0)
            bad = sum(1 for R, (u, v) in cons if (x[u], x[v]) not in R)
            assert bad <= d * len(viol)
            if viol:
                worst = max(worst, bad / len(viol))
    return worst


def main():
    for q in (2, 3, 4, 5, 6):
        for x, y, z in itertools.product(range(q), repeat=3):
            assert enc(med(x, y, z), q) == tuple(med(*c) for c in zip(enc(x, q), enc(y, q), enc(z, q)))
    print("(a) e(med) = maj(e) for q <= 6")
    print(f"(b) {check_b()} random median-closed relations: the implied 2-clauses define exactly e(R)")
    check_c()
    print("(c) two-fan relations and x - y <= c are median-closed for q <= 5")
    print(f"(d) violated constraints <= d * violated clauses on random instances (largest ratio {check_d():.2f})")


if __name__ == "__main__":
    main()
