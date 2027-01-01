"""Brute force checks: pins as gadgets, the spine matrix, the product form over separated decompositions,
and Lemma 2.2. Optional argument: random seed."""
import random, itertools, math, sys
from collections import Counter, deque
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

def prod(a): return math.prod(a)
def msg(ch):
    X = prod(c[1] for c in ch); Zp = prod(c[2] for c in ch)
    A = sum(ch[i][0] * prod(ch[j][1] for j in range(len(ch)) if j != i) for i in range(len(ch)))
    return (X, A + Zp, A)
PIN = {'m': (1, 0, 0), 'f': (0, 1, 1), 'r': (0, 1, 0)}

def all_mm(n, E, forced_in=(), forced_out_unmatched=()):
    """maximal matchings of (n,E) containing forced_in edges, with vertices in forced_out_unmatched unmatched."""
    res = []
    for mask in range(1 << len(E)):
        S = [i for i in range(len(E)) if mask >> i & 1]
        if any(i not in S for i in forced_in): continue
        deg = [0] * n
        for i in S: a, b = E[i]; deg[a] += 1; deg[b] += 1
        if max(deg, default=0) > 1: continue
        if any(deg[v] for v in forced_out_unmatched): continue
        if all(deg[a] or deg[b] for (a, b) in E): res.append(frozenset(S))
    return res

# 1: gadget semantics. m: pendant leaf l, edge vl forced in. f: pendant w with its own pendant w', ww' forced in
# (w matched elsewhere, vw not in M, no requirement on v). r: pendant leaf w forced unmatched (so v must be matched).
def gadget(n, E, pins):
    E = list(E); forced = []; unm = []; N = n
    for v, p in pins.items():
        if p == 'm': E.append((v, N)); forced.append(len(E) - 1); N += 1
        elif p == 'f': E.append((v, N)); E.append((N, N + 1)); forced.append(len(E) - 1); N += 2
        else: E.append((v, N)); unm.append(N); N += 1
    return len(all_mm(N, E, forced, unm))
def rtree(n): return [(i, random.randrange(i)) for i in range(1, n)]
def adjl(n, E):
    a = [[] for _ in range(n)]
    for x, y in E: a[x].append(y); a[y].append(x)
    return a
def dp(n, E, pins, root):
    adj = adjl(n, E)
    def rec(v, par): return msg([rec(c, v) for c in adj[v] if c != par] + ([PIN[pins[v]]] if v in pins else []))
    return rec(root, -1)
cnt = 0
for _ in range(400):
    n = random.randint(1, 9); E = rtree(n)
    pins = {v: random.choice('mfr') for v in random.sample(range(n), random.randint(0, min(4, n)))}
    r = random.randrange(n)
    assert dp(n, E, pins, r)[1] == gadget(n, E, pins)
    # root as port with parent-edge semantics: y <-> m, x <-> f, z <-> r
    if r not in pins:
        u = dp(n, E, pins, r)
        assert u == tuple(gadget(n, E, {**pins, r: p}) for p in 'mfr'); cnt += 1
print('1 ok: DP with pins = gadget brute force (400 trees), root law = message (%d)' % cnt)

# 2: spine map
def N(s, r): return [[0, 1, 0], [1, s, r], [1, s, 0]]
from fractions import Fraction as F
for _ in range(3000):
    k = random.randint(0, 4)
    sides = []
    for _ in range(k):
        m = random.randint(1, 6); Es = rtree(m)
        pins = {v: random.choice('mfr') for v in random.sample(range(m), random.randint(0, min(2, m)))}
        sides.append(dp(m, Es, pins, 0))
    if random.random() < .3: sides.append(random.choice(list(PIN.values())))  # virtual pin at the spine vertex
    u = tuple(random.randint(0, 5) for _ in range(3))
    got = msg([u] + sides)
    X = prod(s[1] for s in sides)
    if X > 0:
        sig = sum(F(s[0], s[1]) for s in sides); rho = prod(F(s[2], s[1]) for s in sides)
        M = N(sig, rho); exp = tuple(X * sum(M[i][j] * u[j] for j in range(3)) for i in range(3))
        assert got == exp
        assert 0 <= rho <= 1
        if all(s not in PIN.values() for s in sides): assert sig >= 1 - rho   # (R) for real sides
    else:
        assert got[0] == 0 and got[1] == got[2] and got[1] % 1 == 0
        c = F(got[1], u[1]) if u[1] else None
        if u[1] == 0: assert got == (0, 0, 0)
print('2 ok: spine map, (R) for real side messages, rank-one case')

# 3: product form
def decomp(n, E):
    adj = adjl(n, E)
    D = [[None] * n for _ in range(n)]
    for s in range(n):
        d = [-1] * n; d[s] = 0; q = deque([s])
        while q:
            a = q.popleft()
            for b in adj[a]:
                if d[b] < 0: d[b] = d[a] + 1; q.append(b)
        D[s] = d
    # groups: pick seeds, grow each group as a connected blob, keep groups >= 3 apart
    W = {}
    for s in random.sample(range(n), n):
        if len(set(W.values())) >= 3: break
        g = len(set(W.values()))
        if any(D[s][w] < 3 for w in W): continue
        blob = [s]
        for _ in range(random.randint(0, 2)):
            c = random.choice([b for a in blob for b in adj[a]] or [s])
            if c not in blob and all(D[c][w] >= 3 for w in W): blob.append(c)
        for b in blob: W[b] = g
    return W, D
checked = multi = 0
for _ in range(120):
    n = random.randint(5, 12); E = rtree(n); W, D = decomp(n, E); adj = adjl(n, E)
    G = sorted(set(W.values()))
    if not G: continue
    gE = {g: [i for i, (a, b) in enumerate(E) if W.get(a) == g or W.get(b) == g] for g in G}
    assert all(not (a in W and b in W and W[a] != W[b]) for a, b in E)
    rest = [v for v in range(n) if v not in W]
    comp = {}; Ks = []
    for v in rest:
        if v in comp: continue
        c = [v]; comp[v] = len(Ks); st = [v]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b not in W and b not in comp: comp[b] = len(Ks); c.append(b); st.append(b)
        Ks.append(c)
    kE = [[i for i, (a, b) in enumerate(E) if a in K and b in K] for K in map(set, Ks)]
    assert sorted(sum(gE.values(), []) + sum(kE, [])) == list(range(len(E)))
    ports = {v: {W[u] for u in adj[v] if u in W} for v in rest}
    assert all(len(s) <= 1 for s in ports.values())
    MM = all_mm(n, E)
    byx = Counter(tuple(tuple(i in S for i in gE[g]) for g in G) for S in MM)
    def zdata(S, p):
        bnd = [i for i, (a, b) in enumerate(E) if p in (a, b) and (a in W or b in W)]
        if any(i in S for i in bnd): return 'm'
        nb = [a if b == p else b for (a, b) in (E[i] for i in bnd)]
        if any(not any(w in E[i] for i in S) for w in nb): return 'r'
        return 'f'
    def fK(k, z):   # brute force count on K with data z
        K = set(Ks[k]); c = 0
        for bits in itertools.product((0, 1), repeat=len(kE[k])):
            S = {e for e, b in zip(kE[k], bits) if b}; deg = Counter()
            for i in S: deg[E[i][0]] += 1; deg[E[i][1]] += 1
            if any(deg[v] + (z.get(v) == 'm') > 1 for v in K): continue
            if any(z.get(v) == 'r' and deg[v] == 0 for v in K): continue
            if all(deg[a] or deg[b] or z.get(a) == 'm' or z.get(b) == 'm' for a, b in (E[i] for i in kE[k])): c += 1
        return c
    for x in itertools.product(*[list(itertools.product((0, 1), repeat=len(gE[g]))) for g in G]):
        S = {e for g, xg in zip(G, x) for e, b in zip(gE[g], xg) if b}
        deg = Counter()
        for i in S: deg[E[i][0]] += 1; deg[E[i][1]] += 1
        w = all(deg[v] <= 1 for v in W) and all(deg[p] <= 1 for p in rest if ports[p]) and \
            all(deg[a] or deg[b] for a, b in E if a in W and b in W)
        if not w: val = 0
        else:
            z = {p: zdata(S, p) for p in rest if ports[p]}
            val = prod(fK(k, z) for k in range(len(Ks)))
        assert val == byx.get(x, 0), (E, W, x)
    checked += 1; multi += len(G) >= 2
print('3 ok: product form on %d decompositions (%d with >= 2 groups)' % (checked, multi))

# 4: Lemma 2.2
def lemma(trials, SEP):
    cases = fails = 0
    for _ in range(trials):
        m = random.randint(6, 12); E = rtree(m); adj = adjl(m, E)
        D = []
        for s in range(m):
            d = [-1] * m; d[s] = 0; q = deque([s])
            while q:
                a = q.popleft()
                for b in adj[a]:
                    if d[b] < 0: d[b] = d[a] + 1; q.append(b)
            D.append(d)
        grp = {}
        for v in random.sample(range(m), m):
            g = random.randrange(3)
            if sum(1 for u in grp if grp[u] == g) >= 3: continue
            if all(D[v][u] >= SEP for u in grp if grp[u] != g): grp[v] = g
        gs = sorted(set(grp.values()))
        if len(gs) < 2: continue
        P = sorted(grp)
        full = set()
        # feasible full data vectors: any matching S of K plus data making it valid
        for mask in range(1 << len(E)):
            S = [i for i in range(len(E)) if mask >> i & 1]; deg = [0] * m
            for i in S: deg[E[i][0]] += 1; deg[E[i][1]] += 1
            if max(deg, default=0) > 1: continue
            opts = [(['m'] if not deg[p] else []) + ['f'] + (['r'] if deg[p] else []) for p in P]
            for vec in itertools.product(*opts):
                z = dict(zip(P, vec))
                if all(deg[a] or deg[b] or z.get(a) == 'm' or z.get(b) == 'm' for a, b in E): full.add(vec)
        part = {tuple(v[i] if mk >> i & 1 else None for i in range(len(P))) for v in full for mk in range(1 << len(P))}
        idx = {p: i for i, p in enumerate(P)}
        perg = {}
        for g in gs:
            Pg = [p for p in P if grp[p] == g]; perg[g] = []
            for vals in itertools.product([None, 'm', 'f', 'r'], repeat=len(Pg)):
                t = [None] * len(P)
                for p, v in zip(Pg, vals): t[idx[p]] = v
                if tuple(t) in part: perg[g].append(dict(zip(Pg, vals)))
        for combo in itertools.product(*perg.values()):
            t = [None] * len(P)
            for c in combo:
                for p, v in c.items(): t[idx[p]] = v
            cases += 1; fails += tuple(t) not in part
    return cases, fails
c, f = lemma(150, 3); print('4 SEP=3: %d combos, %d failures' % (c, f)); assert f == 0
