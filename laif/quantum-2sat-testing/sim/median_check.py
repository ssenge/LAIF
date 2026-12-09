"""Checks for Corollary 7 (templates with a median polymorphism, order encoding into 2SAT).

For a total order 0 < 1 < ... < q-1 on D, the order encoding is e(x) = ([x >= 1], ..., [x >= q-1]).
(a) e(med(x, y, z)) = maj(e(x), e(y), e(z)) coordinatewise, for all x, y, z in D.
(b) For random relations R of arity k <= 3 closed under the median (the median closure of random tuples),
    the set of t in {0,1}^{k(q-1)} that satisfy every 2-clause (and unit clause) implied by e(R) on two
    coordinates is exactly e(R).
(c) The examples of the text are closed under the median: the two-fan relations
    {(a, b) in A x B : a = a0 or b = b0}, and x_u - x_v <= c.
(d) Distance: on 60 random instances with 5 variables, q = 3, arity 2 and 3 and repeated variables, the exact
    distances satisfy tau(I) <= d * tau(F_I), and I is satisfiable if and only if F_I is.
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


def check_d(trials=60):
    """Exact distances: tau(I) <= d * tau(F_I) on small random instances with arity 2 and 3 and repeated variables."""
    worst = 0.0
    for _ in range(trials):
        q, n, d = 3, 5, 3
        cons, deg = [], [0] * n
        for _ in range(3 * n):
            k = rng.choice([2, 2, 3])
            scope = tuple(rng.choice(range(n)) for _ in range(k))
            if all(deg[v] < d for v in set(scope)):
                T = [tuple(rng.randrange(q) for _ in range(k)) for _ in range(rng.randint(1, 3))]
                cons.append((closure(T, k), scope))
                for v in set(scope):
                    deg[v] += 1
        clauses = set()
        for v in range(n):
            for a in range(q - 2):
                clauses.add(((v, a + 1), (v, a), frozenset({(0, 0), (0, 1), (1, 1)})))
        for R, scope in cons:
            ER = {sum((enc(x, q) for x in r), ()) for r in R}
            names = [(v, a) for v in scope for a in range(q - 1)]
            for i, j, allowed in clauses_of(ER, len(names)):
                if len(allowed) < 4:
                    clauses.add((names[i], names[j], frozenset(allowed)))
        tau_I = min(sum(1 for R, sc in cons if tuple(x[v] for v in sc) not in R)
                    for x in itertools.product(range(q), repeat=n))
        keys = [(v, a) for v in range(n) for a in range(q - 1)]
        tau_F = min(sum(1 for c in clauses if (t[c[0]], t[c[1]]) not in c[2])
                    for t in (dict(zip(keys, bits)) for bits in itertools.product((0, 1), repeat=len(keys))))
        assert tau_I <= d * tau_F and (tau_I == 0) == (tau_F == 0), (tau_I, tau_F)
        if tau_F:
            worst = max(worst, tau_I / tau_F)
    return worst


def main():
    for q in (2, 3, 4, 5, 6):
        for x, y, z in itertools.product(range(q), repeat=3):
            assert enc(med(x, y, z), q) == tuple(med(*c) for c in zip(enc(x, q), enc(y, q), enc(z, q)))
    print("(a) e(med) = maj(e) for q <= 6")
    print(f"(b) {check_b()} random median-closed relations: the implied 2-clauses define exactly e(R)")
    check_c()
    print("(c) two-fan relations and x - y <= c are median-closed for q <= 5")
    print(f"(d) exact distances: tau(I) <= d * tau(F_I) and equal satisfiability (largest ratio {check_d():.2f})")


if __name__ == "__main__":
    main()
