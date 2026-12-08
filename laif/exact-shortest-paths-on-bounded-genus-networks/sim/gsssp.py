"""Checks of ../README.md: exact directed SSSP on genus-g embedded graphs by cutting along a tree-cotree cut graph.

python3 -I gsssp.py SEED SECS
Asserts on each instance: |L| = 2g leftover edges, the cut graph is planar (Euler) and connected,
all copies lie on one face, hop diameter bound, and the switch iteration reaches the exact
distances of G within |V(Z)| + 1 oracle runs.
"""
import heapq, math, random, sys, time
from collections import deque
import numpy as np
from scipy.spatial import Delaunay


def faces_of(rot):
    nxt = {}
    for v, nb in rot.items():
        k = len(nb)
        for i, u in enumerate(nb):
            nxt[(u, v)] = (v, nb[(i + 1) % k])   # dart u->v is followed by v->succ_v(u)
    seen, F = set(), []
    for d in nxt:
        if d in seen:
            continue
        f, x = [], d
        while x not in seen:
            seen.add(x)
            f.append(x)
            x = nxt[x]
        F.append(f)
    return F


def instance(rng):
    n = rng.randint(25, 110)
    pts = np.array([[rng.random(), rng.random()] for _ in range(n)])
    E = set()
    for s in Delaunay(pts).simplices:
        for a in range(3):
            u, v = int(s[a]), int(s[(a + 1) % 3])
            E.add((min(u, v), max(u, v)))
    rot = {v: [] for v in range(n)}
    for u, v in E:
        rot[u].append(v)
        rot[v].append(u)
    for v in range(n):
        rot[v].sort(key=lambda u: math.atan2(pts[u][1] - pts[v][1], pts[u][0] - pts[v][0]))
    for _ in range(rng.randint(1, 6)):               # handles: extra edges at random rotation slots
        u, v = rng.sample(range(n), 2)
        if v in rot[u]:
            continue
        rot[u].insert(rng.randrange(len(rot[u]) + 1), v)
        rot[v].insert(rng.randrange(len(rot[v]) + 1), u)
    W = rng.choice([1, 10, 1000])
    w = {}
    for u in rot:
        for v in rot[u]:
            if rng.random() < 0.85:
                w[(u, v)] = rng.randint(1, W)       # directed arcs, some missing
    return n, rot, w


def run(seed):
    rng = random.Random(seed)
    n, rot, w = instance(rng)
    m = sum(len(x) for x in rot.values()) // 2
    F = faces_of(rot)
    g2 = 2 - (n - m + len(F))
    assert g2 >= 0 and g2 % 2 == 0
    g = g2 // 2
    # BFS tree (hops)
    r = rng.randrange(n)
    par, dep = {r: None}, {r: 0}
    q = deque([r])
    while q:
        x = q.popleft()
        for y in rot[x]:
            if y not in par:
                par[y], dep[y] = x, dep[x] + 1
                q.append(y)
    D = max(max(bfs(rot, v).values()) for v in range(n))
    key = lambda u, v: (min(u, v), max(u, v))
    T = {key(v, par[v]) for v in range(n) if par[v] is not None}
    # cotree: spanning tree of the dual on non-tree edges
    fid = {}
    for i, f in enumerate(F):
        for d in f:
            fid[d] = i
    dadj = {i: [] for i in range(len(F))}
    for u in rot:
        for v in rot[u]:
            if u < v and key(u, v) not in T:
                a, b = fid[(u, v)], fid[(v, u)]
                dadj[a].append((b, key(u, v)))
                dadj[b].append((a, key(u, v)))
    C, seenf, q = set(), {0}, deque([0])
    while q:
        a = q.popleft()
        for b, e in dadj[a]:
            if b not in seenf:
                seenf.add(b)
                C.add(e)
                q.append(b)
    assert len(seenf) == len(F)
    L = {key(u, v) for u in rot for v in rot[u] if key(u, v) not in T and key(u, v) not in C}
    assert len(L) == 2 * g, (len(L), g)
    # cut graph Z: T plus L, pruned of degree-1 vertices
    Z = set(T) | L
    deg = {v: 0 for v in range(n)}
    for a, b in Z:
        deg[a] += 1
        deg[b] += 1
    leaves = deque(v for v in range(n) if deg[v] == 1)
    while leaves:
        v = leaves.popleft()
        if deg[v] != 1:
            continue
        e = next(e for e in Z if v in e)
        Z.discard(e)
        deg[v] = 0
        o = e[0] if e[1] == v else e[1]
        deg[o] -= 1
        if deg[o] == 1:
            leaves.append(o)
    VZ = {v for e in Z for v in e}
    if g == 0:
        assert not Z
    assert len(Z) <= 4 * g * D + 2 * g, (len(Z), g, D)
    # copies: wedge of x at z = last Z edge at or before x in ccw order
    def wedge(z, x):
        nb = rot[z]
        i = nb.index(x)
        for j in range(len(nb)):
            y = nb[(i - j) % len(nb)]
            if key(z, y) in Z:
                return (z, y)
        raise AssertionError
    node = lambda z, x: wedge(z, x) if z in VZ else z     # cut vertex holding edge z-x at z
    def wedge_before(z, y):  # wedge ending at Z edge z-y (the one preceding it)
        nb = rot[z]
        i = nb.index(y)
        return wedge(z, nb[(i - 1) % len(nb)])
    arcs = {}   # cut arcs: (a, b) -> weight, list
    crot = {}
    for u in rot:
        for v in rot[u]:
            if key(u, v) in Z:
                continue
            a, b = node(u, v), node(v, u)
            if (u, v) in w:
                arcs.setdefault((a, b), []).append(w[(u, v)])
    zedges = []
    for (u, v) in Z:
        for (x, y) in ((u, v), (v, u)):
            # copy on the face of dart x->y: wedge before e at x, wedge after e at y
            a, b = wedge_before(x, y), wedge(y, x)
            zedges.append((a, b, x, y))
            for (p, q2, s, t) in ((a, b, x, y), (b, a, y, x)):
                if (s, t) in w:
                    arcs.setdefault((p, q2), []).append(w[(s, t)])
    cut_nodes = set()
    und = {}
    for u in rot:
        for v in rot[u]:
            if key(u, v) not in Z:
                a, b = node(u, v), node(v, u)
                und.setdefault(a, set()).add(b)
                cut_nodes |= {a, b}
    for (a, b, x, y) in zedges:
        und.setdefault(a, set()).add(b)
        und.setdefault(b, set()).add(a)
        cut_nodes |= {a, b}
    for v in range(n):
        if v not in VZ:
            cut_nodes.add(v)
    # planarity of the cut by Euler: build its rotation system
    crot = {c: [] for c in cut_nodes}
    eid = 0
    for v in range(n):
        for x in rot[v]:
            if key(v, x) in Z:
                # two copies of the edge at v: one in the wedge before, one in the wedge after
                crot[wedge_before(v, x)].append(('z', key(v, x), (v, x)))
                crot[wedge(v, x)].append(('z', key(v, x), (x, v)))
            else:
                crot[node(v, x)].append(('e', key(v, x)))
    # each half-edge label pairs exactly two ends; trace faces on labelled half-edges
    ends = {}
    for c, lst in crot.items():
        for h in lst:
            ends.setdefault(h, []).append(c)
    assert all(len(x) == 2 for x in ends.values()), 'cut edges pair up'
    Ecut = len(ends)
    other = lambda h, c: ends[h][0] if ends[h][1] == c else ends[h][1]
    nxt = {}
    for c, lst in crot.items():
        k = len(lst)
        for i, h in enumerate(lst):
            nxt[(h, c)] = lst[(i + 1) % k]
    seen, Fc, copy_faces = set(), 0, {}
    for c, lst in crot.items():
        for h in lst:
            if (h, c) in seen:
                continue
            Fc += 1
            hh, cc = h, c
            while (hh, cc) not in seen:
                seen.add((hh, cc))
                if isinstance(cc, tuple):
                    copy_faces.setdefault(Fc, set()).add(cc)
                d = other(hh, cc)           # cross the edge to its other end
                hh, cc = nxt[(hh, d)], d
    allc = {c for c in cut_nodes if isinstance(c, tuple)}
    assert not allc or any(x == allc for x in copy_faces.values()), 'all copies on one face'
    comps = components(und, cut_nodes)
    assert comps == 1, 'cut graph connected'
    assert len(cut_nodes) - Ecut + Fc == 2, ('cut graph planar', len(cut_nodes), Ecut, Fc, g)
    # hop diameter of the cut graph
    Dc = max(max(bfs_und(und, c, cut_nodes).values()) for c in cut_nodes)
    assert Dc <= 4 * D + len(Z), ('cut diameter', Dc, D, len(Z))
    # switch iteration from a random source
    s = rng.randrange(n)
    truth = dijkstra({u: {v: w[(u, v)] for v in rot[u] if (u, v) in w} for u in rot}, s)
    copies = {}
    for c in cut_nodes:
        copies.setdefault(c[0] if isinstance(c, tuple) else c, []).append(c)
    cadj = {}
    for (a, b), ws in arcs.items():
        cadj.setdefault(a, {})[b] = min(ws)
    off = {c: 0 for c in copies[s]}
    it = 0
    while True:
        it += 1
        dist = dijkstra_multi(cadj, off)
        new = {}
        for v, cs in copies.items():
            best = min((dist.get(c, math.inf) for c in cs), default=math.inf)
            if best < math.inf:
                for c in cs:
                    new[c] = best
        if new == off or it > len(VZ) + 3:
            break
        off = new
    for v in range(n):
        got = min((dist.get(c, math.inf) for c in copies[v]), default=math.inf)
        assert got == truth.get(v, math.inf), ('distance', v, got, truth.get(v))
    assert it - 1 <= len(VZ) + 1, ('iterations', it, len(VZ))
    assert g > 0 or it - 1 <= 1
    return dict(n=n, g=g, D=D, Z=len(Z), VZ=len(VZ), runs=it - 1, Dc=Dc)


def bfs(rot, s):
    d, q = {s: 0}, deque([s])
    while q:
        x = q.popleft()
        for y in rot[x]:
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d


def bfs_und(und, s, nodes):
    d, q = {s: 0}, deque([s])
    while q:
        x = q.popleft()
        for y in und.get(x, ()):
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d


def components(und, nodes):
    seen, k = set(), 0
    for s in nodes:
        if s in seen:
            continue
        k += 1
        seen |= set(bfs_und(und, s, nodes))
    return k


def dijkstra(adj, s):
    return dijkstra_multi(adj, {s: 0})


def dijkstra_multi(adj, off):
    dist = dict(off)
    pq = [(d, str(x), x) for x, d in off.items()]
    heapq.heapify(pq)
    while pq:
        d, _, x = heapq.heappop(pq)
        if d > dist[x]:
            continue
        for y, wt in adj.get(x, {}).items():
            if d + wt < dist.get(y, math.inf):
                dist[y] = d + wt
                heapq.heappush(pq, (d + wt, str(y), y))
    return dist


if __name__ == '__main__':
    seed, secs = int(sys.argv[1]), float(sys.argv[2])
    t0, k, mx = time.time(), 0, {}
    while time.time() - t0 < secs:
        st = run(seed * 100000 + k)
        k += 1
        for a, b in st.items():
            mx[a] = max(mx.get(a, 0), b)
        mx['runs_per_VZ'] = max(mx.get('runs_per_VZ', 0), st['runs'] / max(1, st['VZ']))
        mx['runs_over_g'] = max(mx.get('runs_over_g', 0), st['runs'] / max(1, st['g']))
    print('instances', k, 'max', mx)
