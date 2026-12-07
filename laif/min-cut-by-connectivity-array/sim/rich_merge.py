"""Rich-merge contraction after a random 2-out contraction, with the quantum query cost of its searches.

Parts are ranked by (dyadic size class, id). The lowest unprocessed part w searches its adjacency entries for
entries into higher-ranked parts, up to K*k of them. If it finds K*k (rich), it merges into the part at the end
of a uniformly random one of them; else (final) it has found all its edges to higher parts.
At the end every inter-part edge is recorded at its lower end, so the quotient Q' is fully known.
Cost model per processed part: sum_{l<j} sqrt(N/(sol-l)) for the finds, plus sqrt(N) for the failed search of a
final part. Checks: Q' edges == recorded edges (assert), lambda(Q') against the true lambda, cost / (n sqrt k).
usage: [K=..] [FAM=name,..] rich_merge.py [seed] [scale]"""
import sys, math, random, collections, os
import networkx as nx


def clusters(n, s, hubs, hubfrac, rng, ell=2):
    """cliques of size s in a ring, ell random edges between ring neighbours, hubs adjacent to hubfrac*n vertices"""
    adj = [set() for _ in range(n)]
    def add(u, v):
        if u != v: adj[u].add(v); adj[v].add(u)
    C = n // s
    for c in range(C):
        for u in range(c * s, c * s + s):
            for v in range(u + 1, c * s + s): add(u, v)
        d = (c + 1) % C
        for _ in range(ell): add(rng.randrange(c * s, c * s + s), rng.randrange(d * s, d * s + s))
    for h in range(hubs):
        hv = rng.randrange(C * s)
        for w in rng.sample(range(C * s), int(hubfrac * C * s)): add(hv, w)
    return adj


def bad_instance(n, s, k, rng):
    """sqrt(q) big cliques of size sqrt(q)*s, q small cliques of size s, each small attached by k edges to k big ones"""
    q = int((n / (2 * s)) ); p = max(1, int(math.isqrt(q))); bs = p and (q * s) // p
    N0 = p * bs + q * s; adj = [set() for _ in range(N0)]
    def add(u, v):
        if u != v: adj[u].add(v); adj[v].add(u)
    for g in range(p):
        for u in range(g * bs, g * bs + bs):
            for v in range(u + 1, g * bs + bs): add(u, v)
        add(g * bs, ((g + 1) % p) * bs + 1); add(g * bs + 2, ((g + 1) % p) * bs + 3)
    off = p * bs
    for c in range(q):
        for u in range(off + c * s, off + c * s + s):
            for v in range(u + 1, off + c * s + s): add(u, v)
        for g in rng.sample(range(p), min(k, p)): add(rng.randrange(off + c * s, off + c * s + s), g * bs + rng.randrange(bs))
    return adj


def core_periphery(n, s, core, rng, ell=3):
    """clique core of size `core`; rest in cliques of size s, each joined to the core by ell edges"""
    adj = [set() for _ in range(n)]
    def add(u, v):
        if u != v: adj[u].add(v); adj[v].add(u)
    for u in range(core):
        for v in range(u + 1, core): add(u, v)
    for b in range(core, n - s + 1, s):
        for u in range(b, b + s):
            for v in range(u + 1, b + s): add(u, v)
        for _ in range(ell): add(rng.randrange(b, b + s), rng.randrange(core))
    return adj[: core + (n - core) // s * s]


def parts_of(adj, rng, rule):
    n = len(adj); uf = list(range(n))
    def f(x):
        while uf[x] != x: uf[x] = uf[uf[x]]; x = uf[x]
        return x
    dmin = min(len(a) for a in adj)
    for v in range(n):
        nb = list(adj[v]); s = 2 if rule == "2out" else 2 * math.ceil(len(nb) / dmin)
        for _ in range(s): uf[f(v)] = f(rng.choice(nb))
    comp = [f(v) for v in range(n)]; ids = {c: i for i, c in enumerate(sorted(set(comp)))}
    return [ids[c] for c in comp], len(ids)



def rank(size, pid):
    return (size.bit_length(), pid)


def rich_merge(adj, comp0, kk, K, rng):
    n = len(adj)
    uf = list(range(n))
    def f(x):
        while uf[x] != x:
            uf[x] = uf[uf[x]]; x = uf[x]
        return x
    # initial parts: representative = smallest vertex of the 2-out component
    rep = {}
    for v in range(n):
        rep.setdefault(comp0[v], v)
    for v in range(n):
        uf[v] = rep[comp0[v]]
    members = collections.defaultdict(list)
    for v in range(n):
        members[f(v)].append(v)
    final, recorded = set(), set()
    cost, events, procs, waste_lower = 0.0, 0, 0, 0
    inparts = [0] * n
    while True:
        live = [r for r in members if r not in final]
        if not live:
            break
        w = min(live, key=lambda r: rank(len(members[r]), r))
        rw = rank(len(members[w]), w)
        N, sol = 0, []
        for v in members[w]:
            N += len(adj[v])
            for u in adj[v]:
                ru = f(u)
                if ru != w and rank(len(members[ru]), ru) > rw:
                    sol.append((v, u))
                elif ru != w:
                    assert ru in final  # every lower part is final
                    waste_lower += 1
        procs += 1
        for v in members[w]:
            inparts[v] += 1
        S = len(sol); j = min(K * kk, S)
        cost += sum(math.sqrt(N / (S - l)) for l in range(j))
        if S >= K * kk:
            found = rng.sample(sol, K * kk)
            v, u = found[0]  # uniform among all of w's higher edges
            a = f(u)
            for x in members[w]:
                uf[x] = a
            members[a].extend(members.pop(w)); events += 1
        else:
            cost += math.sqrt(max(N, 1))
            final.add(w)
            recorded.update(frozenset(e) for e in sol)
    assert max(inparts) <= n.bit_length()  # Lemma 3(b): at most floor(log2 n) + 1 processed parts
    comp = [f(v) for v in range(n)]
    actual = {frozenset((v, u)) for v in range(n) for u in adj[v] if comp[v] != comp[u]}
    assert actual == recorded, (len(actual), len(recorded))
    Q = nx.Graph()
    Q.add_nodes_from(set(comp))
    for e in recorded:
        v, u = tuple(e); a, b = comp[v], comp[u]
        Q.add_edge(a, b, weight=Q[a][b]["weight"] + 1 if Q.has_edge(a, b) else 1)
    if Q.number_of_nodes() < 2:
        lq = math.inf
    elif not nx.is_connected(Q):
        lq = 0
    else:
        lq = nx.stoer_wagner(Q)[0]
    return lq, cost, procs, events, len(recorded), waste_lower


def regular_inst(n, s, rng):
    """cliques of size s, each with s single edges to s distinct cliques of size 2s, plus a planted 2-edge cut"""
    adj = [set() for _ in range(n)]
    def add(u, v):
        if u != v: adj[u].add(v); adj[v].add(u)
    half = n // 2; bigs, smalls = [], []
    for side in (0, 1):
        x = side * half; lim = x + half
        loc_b, loc_s = [], []
        while x + 3 * s <= lim:
            loc_b.append(list(range(x, x + 2 * s))); x += 2 * s
            loc_s.append(list(range(x, x + s))); x += s
        for c in loc_b + loc_s:
            for i in c:
                for j in c:
                    if i < j: add(i, j)
        for c in loc_s:
            for g in rng.sample(range(len(loc_b)), min(s, len(loc_b))):
                add(rng.choice(c), rng.choice(loc_b[g]))
        for g in range(len(loc_b)):  # chain the big cliques with 3 edges each
            h = (g + 1) % len(loc_b)
            for _ in range(3): add(rng.choice(loc_b[g]), rng.choice(loc_b[h]))
        bigs.append(loc_b)
    for _ in range(2):
        add(rng.choice(bigs[0][0]), rng.choice(bigs[1][0]))
    used = [v for v in range(n) if adj[v]]
    idx = {v: i for i, v in enumerate(used)}
    return [{idx[u] for u in adj[v]} for v in used]


def hub_inst(n, s, hubs, rng):
    """clusters of size s in two halves joined by 2 edges; each hub vertex adjacent to half of its half"""
    adj = [set() for _ in range(n)]
    def add(u, v):
        if u != v: adj[u].add(v); adj[v].add(u)
    half = n // 2
    for side in (0, 1):
        base = side * half; C = half // s
        for c in range(C):
            for u in range(base + c * s, base + c * s + s):
                for v in range(u + 1, base + c * s + s): add(u, v)
            d = (c + 1) % C
            for _ in range(3): add(base + c * s + rng.randrange(s), base + d * s + rng.randrange(s))
        for h in range(hubs):
            hv = base + rng.randrange(C * s)
            for w in rng.sample(range(base, base + C * s), (C * s) // 2): add(hv, w)
    for _ in range(2): add(rng.randrange(half), half + rng.randrange(half))
    return adj


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    X = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
    rng = random.Random(seed)
    fams = [
        ("clusters", lambda: clusters(int(1200 * X), 30, 4, 0.5, rng)),
        ("bad", lambda: bad_instance(int(1600 * X), 16, 3, rng)),
        ("core-per", lambda: core_periphery(int(1200 * X), 20, int(600 * X), rng)),
        ("regular", lambda: regular_inst(int(1500 * X), 20, rng)),
        ("hubs", lambda: hub_inst(int(1200 * X), 25, 6, rng)),
    ]
    print(f"{'family':9} {'n':>5} {'m':>7} {'dlt':>4} {'lam':>3} {'kk':>3} {'t0':>4} {'hits':>5} "
          f"{'cost/n√k':>8} {'√(mnk/δ)/n√k':>12} {'ev':>4} {'|Q|':>5} {'wasteL':>6}")
    for name, gen in fams:
        if os.environ.get("FAM") and name not in os.environ["FAM"].split(","):
            continue
        adj = gen()
        n = len(adj); m = sum(map(len, adj)) // 2; delta = min(map(len, adj))
        G = nx.Graph((v, u) for v in range(n) for u in adj[v] if v < u)
        lam = nx.edge_connectivity(G)
        kk = lam + 1; K = int(os.environ.get("K", 0)) or 8 * math.ceil(math.log2(n)) + 8
        hits, costs = 0, []
        reps = 6
        for _ in range(reps):
            comp0, t0 = parts_of(adj, rng, "2out")
            lq, cost, procs, ev, rec, wl = rich_merge(adj, comp0, kk, K, rng)
            assert lq >= lam
            hits += (min(lq, delta) == lam); costs.append(cost)
        assert hits >= 1  # the minimum over the repetitions is lambda
        c = max(costs) / (n * math.sqrt(kk))
        a = math.sqrt(m * n * kk / delta) / (n * math.sqrt(kk))
        print(f"{name:9} {n:5d} {m:7d} {delta:4d} {lam:3d} {kk:3d} {t0:4d} {hits:2d}/{reps:<2d} "
              f"{c:8.2f} {a:12.2f} {ev:4d} {rec:5d} {wl:6d}")


if __name__ == "__main__":
    main()
