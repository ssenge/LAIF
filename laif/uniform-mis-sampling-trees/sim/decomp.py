"""Centralized simulation of the decomposition of Propositions 3.5 and 3.4 on hard tree families, with randomized level choices in place of the
Cole-Vishkin step. Asserts separation of cut vertices and of groups (D2), the pointer forest and the iteration bound, and reports diameters and radii (D1)."""
import random, sys, math
from collections import deque
sys.setrecursionlimit(100000)

def bfs(adj, srcs, allowed=None, lim=None):
    d = {s: 0 for s in srcs}; q = deque(srcs)
    while q:
        u = q.popleft()
        if lim is not None and d[u] >= lim: continue
        for w in adj[u]:
            if w not in d and (allowed is None or w in allowed): d[w] = d[u]+1; q.append(w)
    return d

def min_sep(adj, label):   # min T-distance between vertices of distinct labels (multi-source trick)
    d = {}; lab = {}; q = deque()
    for v, g in label.items(): d[v] = 0; lab[v] = g; q.append(v)
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in d: d[w] = d[u]+1; lab[w] = lab[u]; q.append(w)
    best = math.inf
    for u in adj:
        for w in adj[u]:
            if lab[u] != lab[w]: best = min(best, d[u]+d[w]+1)
    return best

def set_diam(adj, S, allowed=None):
    S = list(S); d = bfs(adj, [S[0]], allowed); f = max(S, key=lambda v: d[v])
    d = bfs(adj, [f], allowed); return max(d[v] for v in S)

def decompose(adj, L, TH, rng):
    n = len(adj)
    V = {v: {w: [v, w] for w in adj[v]} for v in adj}   # virtual adjacency, real paths v..w
    ptr = {}; C = set(); roots = set(); it = 0
    def orient(P):                  # P[0] -> ... -> P[-1]
        for a, b in zip(P, P[1:]): assert a not in ptr and a not in C; ptr[a] = b
    def cut_path(Rp, lo_root, hi_root):   # Rp real path, ends Rp[0], Rp[-1] (not cut)
        ln = len(Rp)-1; assert ln >= 6*L
        cuts = [3*L + rng.randint(0, min(3*L, ln-6*L))]
        while cuts[-1] + 3*L <= ln - 3*L:
            cuts.append(min(cuts[-1] + rng.randint(3*L, 12*L), ln - 3*L))
        for c in cuts: C.add(Rp[c])
        segs = [(0, cuts[0])] + list(zip(cuts, cuts[1:])) + [(cuts[-1], ln)]
        for k, (a, b) in enumerate(segs):
            inner = list(range(a+1, b))
            if k == 0:                       # points to Rp[0]
                orient([Rp[i] for i in reversed(range(0, b))])
                if lo_root: roots.add(Rp[0])
            elif k == len(segs)-1:
                orient([Rp[i] for i in range(a+1, ln+1)])
                if hi_root: roots.add(Rp[ln])
            else:
                m = (a+b)//2; roots.add(Rp[m])
                if m > a+1: orient([Rp[i] for i in range(a+1, m+1)])
                if m < b-1: orient([Rp[i] for i in reversed(range(m, b))])
    while V:   # cutting splits the virtual tree: it is a virtual FOREST; isolated vertices become roots
        it += 1
        for v in [v for v in V if not V[v]]: roots.add(v); del V[v]
        if not V: break
        leaves = [v for v in V if len(V[v]) == 1 and not (len(V[next(iter(V[v]))]) == 1 and next(iter(V[v])) < v)]
        for l in leaves:
            (u, P), = V[l].items(); orient(P); del V[u][l]; del V[l]
        small = {v for v in V if len(V[v]) <= 2}; seen = set()
        for s in list(small):
            if s in seen or s not in V: continue
            comp = []; q = [s]; seen.add(s)
            while q:
                u = q.pop(); comp.append(u)
                for w in V[u]:
                    if w in small and w not in seen: seen.add(w); q.append(w)
            ends = [x for x in comp if sum(w in small for w in V[x]) < 2]
            x1 = ends[0]; order = [x1]; prev = None
            while True:
                nx = [w for w in V[order[-1]] if w in small and w != prev]
                if not nx: break
                prev = order[-1]; order.append(nx[0])
            big = lambda x: [w for w in V[x] if w not in small]
            e1 = big(order[0]); e2 = big(order[-1]) if len(order) > 1 else big(order[0])[1:]
            if len(order) == 1: e1, e2 = big(x1)[:1], big(x1)[1:]
            Rp = []
            if e1: Rp = V[e1[0]][order[0]][:-1]
            for a, b in zip(order, order[1:]): Rp += V[a][b][:-1]
            Rp += V[order[-1]][e2[0]] if e2 else [order[-1]]
            ln = len(Rp)-1
            for x in comp:
                for w in list(V[x]):
                    if w not in small: del V[w][x]
            for x in comp: del V[x]
            if e1 and e2:
                if ln < TH: V[e1[0]][e2[0]] = Rp; V[e2[0]][e1[0]] = Rp[::-1]
                else: cut_path(Rp, False, False)
            elif e1 or e2:
                if e1: Rp = Rp[::-1]             # now Rp runs leaf-end -> big end
                if ln < TH: orient(Rp)
                else: cut_path(Rp, True, False)
            else:
                if ln < TH: orient(Rp[::-1]); roots.add(Rp[0])
                else: cut_path(Rp, True, True)
        assert it <= math.log2(n) + 3, it
    roots |= set(V)
    for v in adj:
        if v not in C: assert (v in ptr) != (v in roots), v
    return ptr, C, it

def check(adj, L, TH, rng, p_level):
    n = len(adj); ptr, C, it = decompose(adj, L, TH, rng)
    if len(C) >= 2: assert min_sep(adj, {c: c for c in C}) >= 3*L
    par = {v: (ptr.get(v) if ptr.get(v) not in C else None) for v in adj if v not in C}
    kids = {v: [] for v in par}
    for v, p in par.items():
        if p is not None: kids[p].append(v)
    rts = [v for v in par if par[v] is None]
    order = [];
    for r in rts:
        q = [r]
        while q: u = q.pop(); order.append(u); q.extend(kids[u])
    assert len(order) == len(par)            # acyclic, every component has exactly one root
    comp_of = {}
    for r in rts:
        q = [r]
        while q: u = q.pop(); comp_of[u] = r; q.extend(kids[u])
    for v, p in par.items():                 # parent pointers are T-edges; components of T-C match
        if p is not None: assert p in adj[v]
    for u in par:
        for w in adj[u]:
            if w in par: assert comp_of[u] == comp_of[w]
    GM = 16*L; lev = set(); dl = {}
    for u in order:
        p = par[u]
        if p is None: lev.add(u); dl[u] = 0; continue
        d = dl[p]+1
        if d >= GM or (d >= L and rng.random() < p_level): lev.add(u); d = 0
        dl[u] = d
    nearC = bfs(adj, list(C), lim=L) if C else {}
    surv = {z for z in lev if z not in nearC}
    anc = {}; group = {}
    for u in order:
        p = par[u]
        anc[u] = None if p is None else ((p, u) if p in surv else anc[p])
    for z in surv: group[z] = anc[z] if anc[z] is not None else ('top', comp_of[z])
    for c in C: group[c] = ('cut', c)
    sep = min_sep(adj, group) if len(set(group.values())) > 1 else math.inf
    members = {}
    for z, g in group.items(): members.setdefault(g, []).append(z)
    gd = max(set_diam(adj, m) for m in members.values())
    W = set(group); rest = set(adj) - W; krad = 0; seen = set()
    for s in rest:
        if s in seen: continue
        K = bfs(adj, [s], allowed=rest); seen |= set(K)
        krad = max(krad, (set_diam(adj, list(K), allowed=rest)+1)//2)
    cov = {}; zones = {}; maxgap = 0; maxz = 0
    for u in order:                          # depth below nearest surviving level ancestor-or-self/root
        p = par[u]
        cov[u] = 0 if (u in surv or p is None) else cov[p]+1; maxgap = max(maxgap, cov[u])
        zones[u] = (0 if p is None else zones[p]) + (1 if (u in nearC and (p is None or p not in nearC)) else 0)
        maxz = max(maxz, zones[u])
    assert sep >= L, (sep, L)
    return dict(n=n, it=it, cuts=len(C), sep=sep/L, gdiam=gd/L, krad=krad/L, gap=maxgap/L, zones=maxz)

# ---- tree families ----
def from_edges(n, E):
    adj = {v: [] for v in range(n)}
    for a, b in E: adj[a].append(b); adj[b].append(a)
    return adj
def rrt(n, rng): return from_edges(n, [(i, rng.randrange(i)) for i in range(1, n)])
def caterpillar(a, k, rng):
    E = [(i, i+1) for i in range(a-1)]; n = a
    for i in range(a):
        prev = i
        for _ in range(rng.randint(0, k)): E.append((prev, n)); prev = n; n += 1
    return from_edges(n, E)
def spider(legs, lens, rng):
    E = []; n = 1
    for _ in range(legs):
        prev = 0
        for _ in range(rng.choice(lens)): E.append((prev, n)); prev = n; n += 1
    return from_edges(n, E)
def subdiv_binary(depth, slen, rng):       # slen(): length of each subdivided edge
    E = []; n = 1; frontier = [0]
    for _ in range(depth):
        nf = []
        for v in frontier:
            for _ in range(2 if v else 3):
                prev = v
                for _ in range(slen()): E.append((prev, n)); prev = n; n += 1
                nf.append(prev)
        frontier = nf
    return from_edges(n, E)

if __name__ == '__main__':
    rng = random.Random(7); worst = {}
    for L in (2, 3, 4):
        TH = 6*L
        fams = [('rrt', lambda: rrt(1500, rng)), ('cater', lambda: caterpillar(250, 3*TH, rng)),
                ('spider', lambda: spider(30, [TH-1, TH, 2*TH, 5*TH], rng)),
                ('sb_s=TH-1', lambda: subdiv_binary(6, lambda: TH-1, rng)),
                ('sb_s=TH', lambda: subdiv_binary(6, lambda: TH, rng)),
                ('sb_s=L', lambda: subdiv_binary(7, lambda: L, rng)),
                ('sb_rand', lambda: subdiv_binary(6, lambda: rng.randint(1, 3*TH), rng)),
                ('sb_mix', lambda: subdiv_binary(6, lambda: rng.choice([1, TH//2, TH-1, TH, 4*TH]), rng))]
        for name, mk in fams:
            for trial in range(2):
                for pl in (0.0, 0.3, 1.0):
                    r = check(mk(), L, TH, rng, pl)
                    for key in ('it', 'gdiam', 'krad', 'gap', 'zones'):
                        worst[key] = max(worst.get(key, 0), r[key])
                    worst['sep_min'] = min(worst.get('sep_min', 9e9), r['sep'])
                    worst['it_over_log'] = max(worst.get('it_over_log', 0), r['it']/math.log2(r['n']))
            print(L, name, r, flush=True)
    print('WORST over all runs (ratios are /L):', worst)
