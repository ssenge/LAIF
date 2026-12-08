"""Checks for quantum 4-cycle listing by collisions of 2-paths.

A 2-path is (v, {u, w}) with u, w distinct neighbours of v; its value is the endpoint pair {u, w}. For each graph:
- every pair of 2-paths with equal value has different middles and gives a 4-cycle, and every 4-cycle arises from
  exactly two such pairs (its two opposite vertex pairs), so sum over classes of C(c, 2) = 2t;
- P = sum_v C(d_v, 2) <= C(n, 2) + 4t, and the number L of classes with c >= 2 is at most 2t;
- the cost model of the chained walks, n + r + L sqrt(r) + sum_{l<=L} P/sqrt(r l) + P/sqrt(r) + sum_classes
  sqrt(d_min c) with r = min(P^{2/3}(1+t)^{1/3}, P/sqrt(1+t)), is reported against n + n^{4/3}(1+t)^{1/3} + n t^{3/4},
  n^2 + t and m^{4/3} + t.
Families: Erdos-Renyi polarity graphs (no 4-cycle, m about n^{3/2}/2), with planted 4-cycles, random graphs,
random regular-ish graphs. usage: check.py [seed]"""
import sys, math, random, itertools, collections


def polarity(q):
    """vertices: points of PG(2, q), q prime; x ~ y iff x.y = 0 (mod q), x != y. No 4-cycle."""
    pts = []
    for a in range(q):
        for b in range(q):
            pts.append((a, b, 1))
    for a in range(q):
        pts.append((a, 1, 0))
    pts.append((1, 0, 0))
    adj = [set() for _ in pts]
    for i, x in enumerate(pts):
        for j in range(i + 1, len(pts)):
            y = pts[j]
            if (x[0] * y[0] + x[1] * y[1] + x[2] * y[2]) % q == 0:
                adj[i].add(j); adj[j].add(i)
    return adj


def gnp(n, p, rng):
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                adj[i].add(j); adj[j].add(i)
    return adj


def plant(adj, k, rng):
    n = len(adj)
    for _ in range(k):
        a, b, c, d = rng.sample(range(n), 4)
        for x, y in ((a, b), (b, c), (c, d), (d, a)):
            adj[x].add(y); adj[y].add(x)
    return adj


def four_cycles_brute(adj):
    n = len(adj); cyc = set()
    for a in range(n):
        for b in adj[a]:
            for c in adj[b]:
                if c == a:
                    continue
                for d in adj[c]:
                    if d in (a, b) or a not in adj[d]:
                        continue
                    cyc.add(frozenset(frozenset(e) for e in ((a, b), (b, c), (c, d), (d, a))))
    return cyc


def analyse(adj):
    n = len(adj); m = sum(map(len, adj)) // 2
    cls = collections.defaultdict(list)
    P = 0
    for v in range(n):
        nb = sorted(adj[v])
        P += len(nb) * (len(nb) - 1) // 2
        for u, w in itertools.combinations(nb, 2):
            cls[(u, w)].append(v)
    from_pairs = set()
    pair_count = 0
    for (u, w), mids in cls.items():
        for v, x in itertools.combinations(mids, 2):
            assert v != x and v not in (u, w) and x not in (u, w)
            from_pairs.add(frozenset(frozenset(e) for e in ((u, v), (v, w), (w, x), (x, u))))
            pair_count += 1
    cyc = four_cycles_brute(adj)
    t = len(cyc)
    assert from_pairs == cyc and pair_count == 2 * t
    big = [(u, w, len(mids)) for (u, w), mids in cls.items() if len(mids) >= 2]
    L = len(big)
    assert P <= n * (n - 1) // 2 + 4 * t and L <= 2 * t
    deg = [len(a) for a in adj]
    r = max(2.0, min(P ** (2 / 3) * (1 + t) ** (1 / 3), P / math.sqrt(1 + t)))
    walk = r + L * math.sqrt(r) + sum(P / math.sqrt(r * l) for l in range(1, L + 1)) + P / math.sqrt(r)
    lst = sum(math.sqrt(min(deg[u], deg[w]) * c) for u, w, c in big)
    cost = n + walk + lst
    return n, m, P, t, L, cost


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = random.Random(seed)
    fams = []
    for q in (11, 17, 23):
        fams.append((f"polarity q={q}", polarity(q)))
        fams.append((f"polarity+3 q={q}", plant(polarity(q), 3, rng)))
    fams.append(("gnp 300 0.02", gnp(300, 0.02, rng)))
    fams.append(("gnp 400 0.01+5", plant(gnp(400, 0.01, rng), 5, rng)))
    fams.append(("gnp 120 0.2", gnp(120, 0.2, rng)))
    fams.append(("gnp 300 0.08", gnp(300, 0.08, rng)))
    print(f"{'family':18} {'n':>5} {'m':>6} {'P':>7} {'t':>6} {'L':>6} {'cost':>9} {'bound':>12} "
          f"{'n^2+t':>8} {'m^4/3+t':>8}")
    for name, adj in fams:
        n, m, P, t, L, cost = analyse(adj)
        print(f"{name:18} {n:5d} {m:6d} {P:7d} {t:6d} {L:6d} {cost:9.0f} "
              f"{n + n ** (4 / 3) * (1 + t) ** (1 / 3) + n * t ** 0.75:12.0f} {n * n + t:8d} {m ** (4 / 3) + t:8.0f}")


if __name__ == "__main__":
    main()
