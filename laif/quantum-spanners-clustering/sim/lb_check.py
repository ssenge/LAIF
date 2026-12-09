"""Check of the hard instances for weighted (2k-1)-spanners, k = 2 (stretch 3).

P: incidence graph of the projective plane PG(2, q) (girth 6), on the vertex set A. For every edge e = {u, v} of P and
every slot j < s there are fillers w = w[e,j] in F1 and w' = w'[e,j] in F2, chosen greedily. Input y: for each e
at most one j with y[e][j] = 1 (promise). Graph G(y): if y[e][j] = 0 the heavy edges u-w and v-w' (weight 2k), if
y[e][j] = 1 the light edge u-v (weight 1) and the heavy edge w-w'. Every vertex has a fixed list of slots, and the
content of a slot depends on a single bit of y. Asserts, for random y: G(y) is simple, all degrees are independent
of y, each slot's content depends only on its own bit, and every light edge u-v has no other u-v path of weight at
most 2k - 1, so every (2k-1)-spanner contains it, and the number of light edges is the number of occupied
blocks. adversary_counts checks the relation of the adversary bound by enumeration.
usage: lb_check.py [seed]"""
import sys, random, heapq, itertools


def pg2(q):  # q prime
    pts = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    P = [(i, len(pts) + j) for i, x in enumerate(pts) for j, y in enumerate(pts)
         if sum(a * b for a, b in zip(x, y)) % q == 0]
    return 2 * len(pts), P


def build(q, s, rng):
    nA, P = pg2(q)
    nF = nA  # size of each of F1, F2
    usedA = [set() for _ in range(nA)]; ff = set(); slots = {}
    for e, (u, v) in enumerate(P):
        for j in range(s):
            for _ in range(10000):
                w, w2 = rng.randrange(nF), nF + rng.randrange(nF)
                if w not in usedA[u] and w2 not in usedA[v] and frozenset((w, w2)) not in ff:
                    break
            else:
                raise SystemExit("greedy failed")
            usedA[u].add(w); usedA[v].add(w2); ff.add(frozenset((w, w2)))
            slots[e, j] = (nA + w, nA + w2)
    return nA, 2 * nF, P, slots


def graph(nA, nF, P, slots, y, k):
    # adjacency lists: list of (slot key, neighbour, weight); slot keys fixed in advance
    adj = [[] for _ in range(nA + nF)]
    for (e, j), (w, w2) in slots.items():
        u, v = P[e]
        b = y[e] == j
        adj[u].append(((e, j, 'u'), v if b else w, 1 if b else 2 * k))
        adj[v].append(((e, j, 'v'), u if b else w2, 1 if b else 2 * k))
        adj[w].append(((e, j, 'w'), w2 if b else u, 2 * k))
        adj[w2].append(((e, j, 'w2'), w if b else v, 2 * k))
    return adj


def dist_without(adj, s, t, cap):
    d = {s: 0}; pq = [(0, s)]
    while pq:
        dd, x = heapq.heappop(pq)
        if dd > d[x] or dd > cap:
            continue
        for _, z, wt in adj[x]:
            if {x, z} == {s, t} and wt == 1:
                continue
            if dd + wt < d.get(z, 1 << 30):
                d[z] = dd + wt; heapq.heappush(pq, (dd + wt, z))
    return d.get(t, 1 << 30)


def adversary_counts(K, s, t):
    """Relation of Theorem 3: X = inputs with t occupied blocks, Y = t - 1, x ~ y if y clears one 1 of x.
    Asserts every x has t partners, every y has (K - t + 1) s, and at most one partner differs at any bit."""
    def inputs(c):
        for B in itertools.combinations(range(K), c):
            for pos in itertools.product(range(s), repeat=c):
                y = [None] * K
                for b, j in zip(B, pos):
                    y[b] = j
                yield tuple(y)
    X, Y = list(inputs(t)), set(inputs(t - 1))
    R = {x: [x[:b] + (None,) + x[b + 1:] for b in range(K) if x[b] is not None] for x in X}
    back = {}
    for x, ys in R.items():
        assert len(ys) == t and all(y in Y for y in ys)
        for y in ys:
            back.setdefault(y, []).append(x)
    assert all(len(back[y]) == (K - t + 1) * s for y in Y)
    for x, ys in R.items():
        for b in range(K):
            assert sum(y[b] != x[b] for y in ys) <= 1
    for y, xs in back.items():
        for b in range(K):
            for j in range(s):
                assert sum((x[b] == j) != (y[b] == j) for x in xs) <= 1


def main():
    for K, s, t in ((4, 1, 2), (4, 2, 2), (5, 3, 3), (6, 2, 3)):
        adversary_counts(K, s, t)
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); k = 2; runs = 0
    for q, s in ((2, 1), (2, 3), (3, 2), (5, 2), (5, 4)):
        nA, nF, P, slots = build(q, s, rng)
        base = None
        for _ in range(6):
            y = [rng.choice([None] + list(range(s))) for _ in P]
            adj = graph(nA, nF, P, slots, y, k)
            for x in range(len(adj)):  # simple graph, symmetric
                nb = [z for _, z, _ in adj[x]]
                assert len(nb) == len(set(nb)) and x not in nb
                for _, z, wt in adj[x]:
                    assert any(z2 == x and w2 == wt for _, z2, w2 in adj[z])
            keys = [[key for key, _, _ in a] for a in adj]
            if base is None:
                base = keys
            assert keys == base  # slot structure (hence degrees) independent of y
            for e, (u, v) in enumerate(P):
                if y[e] is not None:
                    assert dist_without(adj, u, v, 2 * k - 1) > 2 * k - 1, (q, s, e)
            light = sum(wt == 1 for a in adj for _, _, wt in a) // 2  # spanner reveals the number of occupied blocks
            assert light == sum(z is not None for z in y)
            runs += 1
        # each slot depends on one bit: flipping y[e] between None and j changes only slots (e, j, .)
        e = rng.randrange(len(P)); j = rng.randrange(s)
        y0 = [None] * len(P); y1 = list(y0); y1[e] = j
        a0, a1 = graph(nA, nF, P, slots, y0, k), graph(nA, nF, P, slots, y1, k)
        diff = {key for x in range(len(a0)) for t0, t1 in zip(a0[x], a1[x]) if t0 != t1 for key in [t0[0]]}
        assert {(d[0], d[1]) for d in diff} == {(e, j)}, diff
        print(f"q={q} s={s}: |A|={nA} |F|={nF} K={len(P)} m={len(P) * s * 2} ok")
    print("ok", runs)


if __name__ == "__main__":
    main()
