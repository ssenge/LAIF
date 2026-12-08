"""Checks for the hard instances of Theorem 6 (templates not solved by the basic LP).

For several gap instances I (BLP-feasible and unsatisfiable):
(a) the BLP solution is feasible in exact arithmetic and I has no satisfying assignment;
(b) the matrices W_j and permutations rho_{j,i} exist (rows of W_j are rearrangements of w_v);
(c) on random base graphs, the planted assignment of the yes distribution satisfies every constraint;
(d) on small patterns, the joint law of the labels under the yes distribution is uniform on forests
    (exact enumeration over the hidden permutations), and is not uniform on a 4-cycle that closes a cycle of
    constraint nodes and variable copies;
(e) for every node, Pr over twists [all n columns satisfied] <= Pr over independent coordinates
    [one column satisfied] (exact enumeration for n <= 3 on random assignments).
"""
import itertools
import random
from collections import Counter
from fractions import Fraction as Fr

rng = random.Random(81226)


def perms(n):
    return list(itertools.permutations(range(n)))


def compose(p, q):  # (p o q)(r) = p[q[r]]
    return tuple(p[q[r]] for r in range(len(q)))


def inverse(p):
    inv = [0] * len(p)
    for i, x in enumerate(p):
        inv[x] = i
    return tuple(inv)


# Gap instances: (name, domain size, variables, constraints [(relation as set of tuples, scope)], x, mu)
def k2_triangle():
    ne = {(0, 1), (1, 0)}
    cons = [(ne, (0, 1)), (ne, (1, 2)), (ne, (2, 0))]
    x = {v: {0: Fr(1, 2), 1: Fr(1, 2)} for v in range(3)}
    mu = [{(0, 1): Fr(1, 2), (1, 0): Fr(1, 2)}] * 3
    return "K2 on a triangle", 2, 3, cons, x, mu


def twosat_square():
    cl = lambda s, t: {(a, b) for a in (0, 1) for b in (0, 1) if a == s or b == t}
    cons = [(cl(s, t), (0, 1)) for s in (0, 1) for t in (0, 1)]
    x = {v: {0: Fr(1, 2), 1: Fr(1, 2)} for v in range(2)}
    mu = []
    for R, _ in cons:  # the two tuples of R in which exactly one literal is true, weight 1/2 each
        sgn = [(s, t) for s in (0, 1) for t in (0, 1) if cl(s, t) == R][0]
        ex = [b for b in R if (b[0] == sgn[0]) != (b[1] == sgn[1])]
        mu.append({b: Fr(1, 2) for b in ex})
    return "2SAT on two variables, all four clauses", 2, 2, cons, x, mu


def z3_triangle():
    eq = lambda c: {(a, b) for a in range(3) for b in range(3) if (a - b) % 3 == c}
    cons = [(eq(0), (0, 1)), (eq(0), (1, 2)), (eq(1), (2, 0))]
    x = {v: {a: Fr(1, 3) for a in range(3)} for v in range(3)}
    mu = [{b: Fr(1, 3) for b in R} for R, _ in cons]
    return "x - y = c over Z3 on a triangle", 3, 3, cons, x, mu


def lin3_pair():
    par = lambda c: {t for t in itertools.product((0, 1), repeat=3) if sum(t) % 2 == c}
    cons = [(par(0), (0, 1, 2)), (par(1), (0, 1, 2))]
    x = {v: {0: Fr(1, 2), 1: Fr(1, 2)} for v in range(3)}
    mu = [{t: Fr(1, 4) for t in R} for R, _ in cons]
    return "3LIN over Z2, x+y+z = 0 and = 1", 2, 3, cons, x, mu


def check_gap(inst):
    name, q, nv, cons, x, mu = inst
    for v in range(nv):
        assert sum(x[v].values()) == 1
    for (R, scope), m in zip(cons, mu):
        assert sum(m.values()) == 1 and all(b in R for b in m)
        for i, v in enumerate(scope):
            for a in range(q):
                assert sum(p for b, p in m.items() if b[i] == a) == x[v].get(a, 0), (name, i, a)
    for asg in itertools.product(range(q), repeat=nv):
        assert not all(tuple(asg[v] for v in scope) in R for R, scope in cons), name
    return name


def build_W(inst):
    name, q, nv, cons, x, mu = inst
    den = 1
    for d in [p.denominator for m in mu for p in m.values()] + [p.denominator for v in x for p in x[v].values()]:
        den = den * d // __import__("math").gcd(den, d)
    n = den
    w = {v: tuple(a for a in range(q) for _ in range(int(x[v].get(a, 0) * n))) for v in range(nv)}
    Ws, rhos = [], []
    for (R, scope), m in zip(cons, mu):
        cols = [b for b in sorted(m) for _ in range(int(m[b] * n))]
        assert len(cols) == n
        W = [tuple(c[i] for c in cols) for i in range(len(scope))]
        rho = []
        for i, v in enumerate(scope):
            assert Counter(W[i]) == Counter(w[v])
            used, r = set(), []
            for val in W[i]:  # W[i][r] = w_v[rho(r)]
                s = next(s for s in range(n) if w[v][s] == val and s not in used)
                used.add(s)
                r.append(s)
            rho.append(tuple(r))
            assert all(W[i][t] == w[v][rho[i][t]] for t in range(n))
        Ws.append(W)
        rhos.append(rho)
    return n, w, Ws, rhos


def check_planted(inst, n, w, Ws, rhos, M=40, T=2, trials=5):
    name, q, nv, cons, x, mu = inst
    colours = [(j, i, t) for t in range(T) for j in range(len(cons)) for i in range(len(cons[j][1]))]
    P = perms(n)
    count = 0
    for _ in range(trials):
        match = {}
        for col in colours:
            pts = list(range(M))
            rng.shuffle(pts)
            match[col] = {}
            for a in range(0, M, 2):
                match[col][pts[a]] = pts[a + 1]
                match[col][pts[a + 1]] = pts[a]
        pi = {(v, y): rng.choice(P) for v in range(nv) for y in range(M)}
        tau = {(j, t, y): rng.choice(P) for j in range(len(cons)) for t in range(T) for y in range(M)}
        z = {(v, y, s): w[v][pi[(v, y)][s]] for v in range(nv) for y in range(M) for s in range(n)}
        for t in range(T):
            for j, (R, scope) in enumerate(cons):
                for xx in range(M):
                    ys = [match[(j, i, t)][xx] for i in range(len(scope))]
                    gs = [compose(inverse(pi[(scope[i], ys[i])]), compose(rhos[j][i], tau[(j, t, xx)]))
                          for i in range(len(scope))]
                    for r in range(n):
                        tup = tuple(z[(scope[i], ys[i], gs[i][r])] for i in range(len(scope)))
                        assert tup in R, (name, j, r)
                        count += 1
    return count


def label_law(edges, n, kinds):
    """Exact joint law of the labels (g_{x->y}, g_{y->x}) on pattern edges under the yes distribution.

    edges: list of (x, y, colour) with colour = (j, i); kinds[(j, i)] = variable v_{j,i}; rho = identity
    (rho only shifts labels by a fixed permutation, which preserves uniformity)."""
    P = perms(n)
    hidden = sorted({("pi", kinds[c], u) for x, y, c in edges for u in (x, y)} |
                    {("tau", c[0], u) for x, y, c in edges for u in (x, y)})
    law = Counter()
    for vals in itertools.product(range(len(P)), repeat=len(hidden)):
        h = dict(zip(hidden, (P[k] for k in vals)))
        lab = []
        for x, y, c in edges:
            v, j = kinds[c], c[0]
            lab.append((compose(inverse(h[("pi", v, y)]), h[("tau", j, x)]),
                        compose(inverse(h[("pi", v, x)]), h[("tau", j, y)])))
        law[tuple(lab)] += 1
    total = len(P) ** len(hidden)
    return law, total, len(P) ** (2 * len(edges))


def check_forests():
    kinds = {(0, 0): "a", (0, 1): "b", (1, 0): "b", (1, 1): "a"}
    out = []
    for n in (2, 3):
        pats = [("path", [(0, 1, (0, 0)), (1, 2, (0, 1))])]
        if n == 2:  # 10 hidden permutations: 6^10 assignments for n = 3 is too slow
            pats.append(("star", [(0, 1, (0, 0)), (0, 2, (0, 1)), (0, 3, (1, 1))]))
        for name, edges in pats:
            law, total, size = label_law(edges, n, kinds)
            assert len(law) == size and len(set(law.values())) == 1, (name, n)
            out.append((name, n))
        if n == 2:
            # base-graph cycles that close no cycle of constraint nodes and variable copies keep the uniform law
            law, total, size = label_law([(0, 1, (0, 0)), (0, 1, (1, 1))], n, kinds)
            assert len(law) == size and len(set(law.values())) == 1
            # a 4-cycle that closes a cycle node(0, x0) - var(b, y2) - node(1, x3) - var(a, y1) is not uniform
            law, total, size = label_law([(0, 1, (0, 0)), (0, 2, (0, 1)), (3, 2, (1, 0)), (3, 1, (1, 1))], n, kinds)
            assert len(law) < size
    return out


def check_rounding(trials=300):
    worst = Fr(0)
    for _ in range(trials):
        n, k, q = rng.choice([(2, 2, 2), (3, 2, 2), (3, 2, 3), (2, 3, 2), (3, 3, 2)])
        R = {t for t in itertools.product(range(q), repeat=k) if rng.random() < 0.6}
        Z = [tuple(rng.randrange(q) for _ in range(n)) for _ in range(k)]
        P = perms(n)
        good = sum(1 for gs in itertools.product(P, repeat=k)
                   if all(tuple(Z[i][gs[i][r]] for i in range(k)) in R for r in range(n)))
        p_all = Fr(good, len(P) ** k)
        p_one = Fr(sum(1 for ss in itertools.product(range(n), repeat=k)
                       if tuple(Z[i][ss[i]] for i in range(k)) in R), n ** k)
        assert p_all <= p_one
        worst = max(worst, p_all - p_one)
    return trials


def main():
    for inst in (k2_triangle(), twosat_square(), z3_triangle(), lin3_pair()):
        name = check_gap(inst)
        n, w, Ws, rhos = build_W(inst)
        c = check_planted(inst, n, w, Ws, rhos)
        print(f"(a-c) {name}: BLP feasible, unsatisfiable, n = {n}; planted yes satisfies {c} constraints")
    print(f"(d) forest patterns uniform: {check_forests()}; a cycle of constraint nodes and variable copies is not")
    print(f"(e) rounding inequality holds on {check_rounding()} random nodes")


if __name__ == "__main__":
    main()
