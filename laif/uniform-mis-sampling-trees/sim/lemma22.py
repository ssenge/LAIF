"""Brute force of Lemma 2.2: partial port data that are feasible group by group are jointly feasible when ports of distinct groups are far apart.
Port value: 0 = in S, 1 = out and dominated from outside, 2 = out and to be dominated inside."""
import itertools, random, sys
from collections import deque
def rtree(m):
    return [(i, random.randrange(i)) for i in range(1, m)]
def dists(m, E):
    adj = [[] for _ in range(m)]
    for a, b in E: adj[a].append(b); adj[b].append(a)
    D = []
    for s in range(m):
        d = [-1]*m; d[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if d[w] < 0: d[w] = d[u]+1; q.append(w)
        D.append(d)
    return adj, D
def allowed_sets(m, adj, ports):
    out = set()
    for mask in range(1 << m):
        if any((mask >> a) & 1 and (mask >> b) & 1 for a in range(m) for b in adj[a]): continue
        dom = [any((mask >> w) & 1 for w in adj[v]) for v in range(m)]
        ok = True; al = []
        for v in range(m):
            inS = (mask >> v) & 1
            if v in ports:
                al.append(frozenset([0]) if inS else (frozenset([1, 2]) if dom[v] else frozenset([1])))
            elif not inS and not dom[v]: ok = False; break
        if ok: out.add(tuple(al))
    return out
def feas(sets, ports, part):  # part: dict port->value
    idx = {p: i for i, p in enumerate(ports)}
    return any(all(val in s[idx[p]] for p, val in part.items()) for s in sets)
def run(SEP, trials, seed):
    random.seed(seed); cases = fails = 0; ex = None
    for _ in range(trials):
        m = random.randint(8, 15); E = rtree(m); adj, D = dists(m, E)
        k = random.randint(2, 3); grp = {}
        for v in random.sample(range(m), m):
            g = random.randrange(k)
            if len([u for u in grp if grp[u] == g]) >= 3: continue
            if all(D[v][u] >= SEP for u in grp if grp[u] != g): grp[v] = g
        groups = sorted(set(grp.values()))
        if len(groups) < 2: continue
        ports = sorted(grp); sets = allowed_sets(m, adj, ports)
        per = {g: [p for p in ports if grp[p] == g] for g in groups}
        feasG = {}
        for g in groups:
            feasG[g] = []
            for vals in itertools.product([None, 0, 1, 2], repeat=len(per[g])):
                part = {p: v for p, v in zip(per[g], vals) if v is not None}
                if feas(sets, ports, part): feasG[g].append(part)
        for combo in itertools.product(*[feasG[g] for g in groups]):
            part = {}
            for c in combo: part.update(c)
            cases += 1
            if not feas(sets, ports, part):
                fails += 1; ex = ex or (E, grp, part)
    return cases, fails, ex
c, f, _ = run(4, 400, 1); print('SEP=4: %d combos, %d failures' % (c, f)); assert f == 0 and c > 10000
c, f, ex = run(3, 400, 2); print('SEP=3: %d combos, %d failures (shows where the hypothesis bites)' % (c, f), ex)
