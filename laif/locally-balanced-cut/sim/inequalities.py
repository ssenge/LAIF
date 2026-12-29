# Checks the volume accounting of the proof on random graphs with hubs and low-degree vertices.
import itertools, math, random, sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def graph(n, hubs, p_low, p_hub):
    E = set()
    for u in range(n):
        for v in range(u + 1, n):
            p = p_hub if (u < hubs or v < hubs) else p_low
            if random.random() < p: E.add((u, v))
    adj = {u: set() for u in range(n)}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    return E, adj

def phi(E, c): return sum(c[u] == c[v] for u, v in E)
def vol(S, adj): return sum(len(adj[u]) for u in S)

def best(E, c, S):  # l*_S: best relabelling of S, returns (Imp, colouring)
    S = list(S); b0 = phi(E, c); bi, bc = 0, dict(c)
    for bits in itertools.product((0, 1), repeat=len(S)):
        d = dict(c); d.update(zip(S, bits)); i = b0 - phi(E, d)
        if i > bi: bi, bc = i, d
    return bi, bc

def ir(E, adj, c, S):
    return best(E, c, S)[0] / vol(S, adj) if S and vol(S, adj) else 0.0

def subsets(S):
    S = list(S)
    for r in range(1, len(S) + 1):
        yield from itertools.combinations(S, r)

def minimal(E, adj, c, S):  # minimal improving subset (Def 3.2, volume version) with IR >= IR(S)
    S = frozenset(S); x = ir(E, adj, c, S)
    while True:
        nxt = next((frozenset(T) for T in subsets(S) if ir(E, adj, c, T) > x + 1e-12), None)
        if nxt is None: return S, x
        S, x = nxt, ir(E, adj, c, nxt)

def dist_from(adj, v):
    D = {v: 0}; fr = [v]
    while fr:
        nf = []
        for u in fr:
            for w in adj[u]:
                if w not in D: D[w] = D[u] + 1; nf.append(w)
        fr = nf
    return D

checks = dict(flip=0, A4=0, irle1=0, A6=0, A7=0, final=0)
for trial in range(60):
    n = random.randint(7, 11); hubs = random.randint(1, 3)
    E, adj = graph(n, hubs, 0.25, 0.85)
    if not E: continue
    c = {u: random.randint(0, 1) for u in range(n)}
    eps = random.choice([0.02, 0.05, 0.1, 0.2])
    # (1) sequential violated-vertex flips: gain > 2 eps deg, gain >= 1, singleton IR_vol > 2 eps
    cc = dict(c); steps = 0
    while True:
        viol = [v for v in adj if adj[v] and
                sum(cc[w] == cc[v] for w in adj[v]) - sum(cc[w] != cc[v] for w in adj[v]) > 2 * eps * len(adj[v])]
        if not viol: break
        v = random.choice(viol); b = phi(E, cc); cc[v] ^= 1; g = b - phi(E, cc)
        assert g >= 1 and g > 2 * eps * len(adj[v]) and ir(E, adj, {**cc, v: cc[v] ^ 1}, {v}) > 2 * eps
        steps += 1; checks['flip'] += 1
    # final state: no singleton with IR_vol > 2 eps, and every vertex (1/2-eps)-balanced
    for v in adj:
        if adj[v]:
            assert sum(cc[w] != cc[v] for w in adj[v]) >= (0.5 - eps) * len(adj[v]) - 1e-9
            assert ir(E, adj, cc, {v}) <= 2 * eps + 1e-12
    checks['final'] += 1
    # (2) Lemma A.4 with Gamma = 1, and IR_vol <= 1
    nonis = [v for v in adj if adj[v]]
    for _ in range(5):
        S = random.sample(nonis, min(len(nonis), random.randint(2, 6)))
        B = S[:random.randint(1, len(S) - 1)]; A = [x for x in S if x not in B]
        eab = sum(1 for u, v in E if (u in A and v in B) or (u in B and v in A))
        assert best(E, c, S)[0] <= best(E, c, A)[0] + best(E, c, B)[0] + 2 * eab
        assert ir(E, adj, c, S) <= 1 + 1e-12
        checks['A4'] += 1; checks['irle1'] += 1
    # (3) Lemma A.6' : minimal S with IR x, any v in S, delta: the ball C_{k-1} has IR >= x - delta
    S0 = random.sample(nonis, min(len(nonis), 6))
    if best(E, c, S0)[0] > 0:
        S, x = minimal(E, adj, c, S0)
        for delta in (0.05, 0.2, 0.5):
            if not delta < x: continue
            for v in S:
                D = dist_from(adj, v)
                C = lambda i: [u for u in S if D.get(u, 10**9) <= i]
                k = 1
                while not vol(C(k), adj) <= (1 + delta / 2) * vol(C(k - 1), adj): k += 1
                A = C(k - 1); Bs = [u for u in S if u not in A]
                eab = sum(1 for a, b in E if (a in A and b in Bs) or (a in Bs and b in A))
                assert eab <= vol(C(k), adj) - vol(A, adj) <= delta / 2 * vol(A, adj) + 1e-9
                assert ir(E, adj, c, A) >= x - delta - 1e-12
                assert k - 1 <= math.log(2 * len(E)) / math.log(1 + delta / 2) + 1e-9
                checks['A6'] += 1
    # (4) Lemma A.7' core inequality: random sequence of improving sets (single steps), merge by H-ball
    cc = dict(c); seq = []
    for _ in range(12):
        T = random.sample(nonis, random.randint(1, 3)); i, d = best(E, cc, T)
        if i > 0:
            T2, _ = minimal(E, adj, cc, T); i2, d2 = best(E, cc, T2)
            seq.append((frozenset(T2), {u: d2[u] for u in T2}, i2)); cc = d2
    if seq:
        beta = min(i / vol(T, adj) for T, _, i in seq)
        near = lambda X, Y: any(y in X or adj[y] & X for y in Y)
        h = len(seq); Hadj = {a: {b for b in range(h) if b != a and near(seq[a][0], seq[b][0])} for a in range(h)}
        for z in range(h):
            for kk in range(h):
                ball = {z}
                for _ in range(kk): ball |= {b for a in ball for b in Hadj[a]}
                ball1 = ball | {b for a in ball for b in Hadj[a]}
                f = dict(c)
                for a in sorted(ball1): f.update(seq[a][1])
                imp = phi(E, c) - phi(E, f)
                wk = sum(vol(seq[a][0], adj) for a in ball); wk1 = sum(vol(seq[a][0], adj) for a in ball1)
                assert imp >= beta * wk - (wk1 - wk) - 1e-9, (imp, beta, wk, wk1)
                Ahat = set().union(*(seq[a][0] for a in ball1))
                assert vol(Ahat, adj) <= wk1
                checks['A7'] += 1
print("all asserts pass", checks)
