"""Checks for Theorem 4 and Corollary 5 of the quantum 2SAT testing folder.

(a) t-wise uniformity behind Theorem 4: for 3Sum_G constraints on a union of random 3-partite perfect
    matchings, every peelable set S of hyperedges (each has a vertex absent from all earlier ones) gives a
    surjective map tau -> (b_C)_{C in S}, so the right-hand sides of the YES distribution restricted to S
    are uniform, as in the NO distribution. Checked by exact rank over Z_p and by exhaustive counting on a
    small case. A family where every vertex is covered twice is not peelable and is not uniform.
(b) Reductions behind Corollary 5, by brute force on small instances:
    padding 2-EQU into k-EQU with fresh variables keeps the removal distance tau unchanged;
    the reduction of k-EQU to 2-EQU and then to a graph on literals keeps satisfiability both ways and
    keeps the distance within the factors of the source (tau' >= 2 tau / k after the first step, and the
    graph distance at least tau' / (2 d') after the second, d' = (k - 1) d).
"""
import itertools
import random

rng = random.Random(20261208)


def rank_mod_p(rows, p):
    rows = [r[:] for r in rows]
    rank, col, ncols = 0, 0, len(rows[0]) if rows else 0
    while rank < len(rows) and col < ncols:
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        rows[rank] = [(x * inv) % p for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col] % p:
                f = rows[i][col]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rank])]
        rank += 1
        col += 1
    return rank


def matchings(n, d):
    edges = []
    for _ in range(d):
        p2, p3 = list(range(n)), list(range(n))
        rng.shuffle(p2)
        rng.shuffle(p3)
        edges += [((j, 0), (p2[j], 1), (p3[j], 2)) for j in range(n)]
    return edges


def peelable(S):
    seen, rest = set(), list(S)
    order = []
    # greedy from the end: remove a hyperedge with a vertex of degree 1 within the remaining family
    while rest:
        cnt = {}
        for e in rest:
            for v in e:
                cnt[v] = cnt.get(v, 0) + 1
        k = next((i for i, e in enumerate(rest) if any(cnt[v] == 1 for v in e)), None)
        if k is None:
            return False
        order.append(rest.pop(k))
    return True


def part_a():
    p, n, d = 3, 40, 3
    E = matchings(n, d)
    verts = sorted({v for e in E for v in e})
    idx = {v: i for i, v in enumerate(verts)}
    checked = 0
    for t in range(1, 13):
        for _ in range(200):
            # a connected-ish family: grow from a random edge through shared vertices
            S = [rng.choice(E)]
            while len(S) < t:
                v = rng.choice([v for e in S for v in e])
                cand = [e for e in E if v in e and e not in S]
                S.append(rng.choice(cand) if cand else rng.choice([e for e in E if e not in S]))
            rows = [[1 if v in e else 0 for v in verts] for e in S]
            if peelable(S):
                assert rank_mod_p(rows, p) == len(S), "peelable family must be independent"
                checked += 1
    # exhaustive count on a small peelable family over Z_3: every b in G^S has the same number of preimages
    S = [((0, 0), (0, 1), (0, 2)), ((0, 0), (1, 1), (1, 2)), ((1, 0), (1, 1), (2, 2))]
    assert peelable(S)
    vs = sorted({v for e in S for v in e})
    counts = {}
    for tau in itertools.product(range(p), repeat=len(vs)):
        a = dict(zip(vs, tau))
        b = tuple(sum(a[v] for v in e) % p for e in S)
        counts[b] = counts.get(b, 0) + 1
    assert len(counts) == p ** len(S) and len(set(counts.values())) == 1
    # a family covering each vertex twice is not peelable; over Z_2 its right-hand sides sum to 0
    # (2 x 2 grid of vertices per part, 4 hyperedges, each vertex in exactly 2): sum is constrained
    T = [((0, 0), (0, 1), (0, 2)), ((0, 0), (1, 1), (1, 2)), ((1, 0), (0, 1), (1, 2)), ((1, 0), (1, 1), (0, 2))]
    assert not peelable(T)
    vs = sorted({v for e in T for v in e})
    rows = [[1 if v in e else 0 for v in vs] for e in T]
    assert rank_mod_p(rows, 2) < len(T)  # dependent over Z_2 (every vertex twice), so G = Z_2 is not uniform
    return checked


def tau_equ(nvars, cons):
    """cons: list of tuples of literals (var, sign); constraint holds iff all literal values are equal."""
    best = len(cons)
    for a in itertools.product((0, 1), repeat=nvars):
        viol = sum(1 for c in cons if len({a[v] ^ s for v, s in c}) > 1)
        best = min(best, viol)
    return best


def tau_graph_bip(nv, edges):
    best = len(edges)
    for a in itertools.product((0, 1), repeat=nv):
        best = min(best, sum(1 for u, v in edges if a[u] == a[v]))
    return best


def part_b():
    trials = 0
    for _ in range(150):
        # padding: 2-EQU (signed edges) into k-EQU with fresh variables
        n, m, k = rng.randint(3, 6), rng.randint(3, 7), rng.choice((3, 4))
        two = []
        for _ in range(m):
            u, v = rng.sample(range(n), 2)
            two.append(((u, 0), (v, rng.randint(0, 1))))
        padded, nxt = [], n
        for (u, su), (v, sv) in two:
            fresh = [(nxt + i, 0) for i in range(k - 2)]
            nxt += k - 2
            padded.append(((u, su), (v, sv), *fresh))
        if nxt <= 16:
            assert tau_equ(n, two) == tau_equ(nxt, padded)
        # k-EQU -> 2-EQU -> graph on literals
        n, m, k = rng.randint(3, 7), rng.randint(2, 6), 3
        kc = [tuple((v, rng.randint(0, 1)) for v in rng.sample(range(n), k)) for _ in range(m)]
        t = tau_equ(n, kc)
        twoc = [(c[i], c[j]) for c in kc for i in range(k) for j in range(i + 1, k)]
        t2 = tau_equ(n, twoc)
        assert (t == 0) == (t2 == 0)
        assert t2 >= t, "each removed pair constraint can only fix one k-constraint"
        # graph on 2n literal vertices: variable edges and two edges per 2-EQU constraint
        lit = lambda v, s: 2 * v + s
        ge = [(2 * v, 2 * v + 1) for v in range(n)]
        for (u, su), (v, sv) in twoc:
            ge += [(lit(u, su), lit(v, 1 - sv)), (lit(u, 1 - su), lit(v, sv))]
        tg = tau_graph_bip(2 * n, ge)
        assert (tg == 0) == (t2 == 0)
        deg = max(sum(1 for c in kc if any(x == v for x, _ in c)) for v in range(n))
        assert 2 * (k - 1) * deg * tg >= t2  # canonicalization of [12, Lemma E.2]
        trials += 1
    return trials


if __name__ == "__main__":
    a = part_a()
    b = part_b()
    print(f"(a) {a} peelable families of 1..12 hyperedges independent over Z_3; exhaustive uniformity ok")
    print(f"(b) {b} random instances: padding keeps tau, literal-graph reduction keeps satisfiability and ratios")
