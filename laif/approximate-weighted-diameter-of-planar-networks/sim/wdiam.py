"""Checks of the lemmas of ../README.md on random weighted plane graphs.

python3 -I wdiam.py SEED SECS        main lane, asserts every lemma on each instance
python3 -I wdiam.py ctl SEED SECS    negative controls (each must fail somewhere):
    noskel: no skeleton portals; samechild: Lemma 1 on pairs in one child; smallnet: nets of radius 0

The decomposition is a recursive one along paths of an approximate shortest-path tree T:
each non-leaf bag takes as separator the tree paths, inside the bag, from two of its vertices
up to the top of their component of T[X]. It has the properties the note uses (the separator is
a union of paths of T, every vertex off the separator lies in exactly one child, with all its
edges), but it is not the decomposition of [1] and is not balanced in the worst case.
"""
import heapq, math, random, sys, time
import numpy as np
from scipy.spatial import Delaunay


class Fail(Exception):
    pass


def check(c, msg):
    if not c:
        raise Fail(msg)


# ---------------------------------------------------------------- instances
def instance(rng):
    n = rng.randint(30, 140)
    pts = np.array([[rng.random(), rng.random()] for _ in range(n)])
    tri = Delaunay(pts)
    E = set()
    for s in tri.simplices:
        for a in range(3):
            u, v = int(s[a]), int(s[(a + 1) % 3])
            E.add((min(u, v), max(u, v)))
    E = sorted(E)
    rng.shuffle(E)
    W = rng.choice([1, 5, 100, 10000])
    keep_p = rng.choice([1.0, 0.8, 0.6])
    adj = {v: {} for v in range(n)}
    # spanning tree first so the graph stays connected, then a random subset of the rest
    par = list(range(n))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    rest = []
    for (u, v) in E:
        ru, rv = find(u), find(v)
        w = rng.randint(1, W)
        if ru != rv:
            par[ru] = rv
            adj[u][v] = adj[v][u] = w
        else:
            rest.append((u, v, w))
    for (u, v, w) in rest:
        if rng.random() < keep_p:
            adj[u][v] = adj[v][u] = w
    rot = {}
    for v in range(n):
        nb = list(adj[v])
        nb.sort(key=lambda u: math.atan2(pts[u][1] - pts[v][1], pts[u][0] - pts[v][0]))
        rot[v] = nb
    return n, adj, rot


def dijkstra(adj, src, allowed=None, wfun=None):
    dist = {src: 0}
    pq = [(0, src)]
    while pq:
        d, x = heapq.heappop(pq)
        if d > dist[x]:
            continue
        for y, w in adj[x].items():
            if allowed is not None and y not in allowed:
                continue
            if wfun is not None:
                w = wfun(x, y, w)
            nd = d + w
            if nd < dist.get(y, math.inf):
                dist[y] = nd
                heapq.heappush(pq, (nd, y))
    return dist


# ---------------------------------------------------------------- tree T and decomposition
def approx_tree(n, adj, r, delta, rng):
    pert = {}
    for x in adj:
        for y in adj[x]:
            if x < y:
                pert[(x, y)] = 1 + delta * rng.random()
    wf = lambda x, y, w: w * pert[(min(x, y), max(x, y))]
    dist = {r: 0.0}
    parent = {r: None}
    pq = [(0.0, r)]
    while pq:
        d, x = heapq.heappop(pq)
        if d > dist[x]:
            continue
        for y, w in adj[x].items():
            nd = d + wf(x, y, w)
            if nd < dist.get(y, math.inf):
                dist[y] = nd
                parent[y] = x
                heapq.heappush(pq, (nd, y))
    ell = {}
    order = sorted(range(n), key=lambda v: dist[v])
    for v in order:
        ell[v] = 0 if parent[v] is None else ell[parent[v]] + adj[v][parent[v]]
    return parent, ell


def root_path(parent, v):
    out = []
    while v is not None:
        out.append(v)
        v = parent[v]
    return out


class Bag:
    def __init__(self, verts, inner, par, depth):
        self.V = verts            # vertex set X
        self.inner = inner        # X°: vertices whose chain reaches X
        self.par = par
        self.depth = depth
        self.S = set()
        self.ends = []
        self.children = []
        self.child_of = {}
        self.leaf = False


def decompose(n, adj, parent, rng, leafsize):
    bags = []
    root = Bag(set(range(n)), set(range(n)), None, 0)
    todo = [root]
    while todo:
        X = todo.pop()
        bags.append(X)
        if len(X.inner) <= leafsize:
            X.leaf = True
            continue
        best = None
        cand = list(X.inner)
        for _ in range(12):
            a, b = rng.choice(cand), rng.choice(cand)
            S = set()
            for s in (a, b):
                v = s
                while v is not None and v in X.V:
                    S.add(v)
                    v = parent[v]
            comps = components(adj, X.inner - S)
            big = max([len(c) for c in comps] + [0])
            if best is None or big < best[0]:
                best = (big, a, b, S, comps)
        _, a, b, S, comps = best
        X.S, X.ends = S, [a, b]
        for i, C in enumerate(comps):
            Y = set(C)
            for y in C:
                for z in adj[y]:
                    Y.add(z)
            ch = Bag(Y, set(C), X, X.depth + 1)
            X.children.append(ch)
            for y in C:
                X.child_of[y] = i
            todo.append(ch)
    return root, bags


def components(adj, verts):
    seen, out = set(), []
    for s in verts:
        if s in seen:
            continue
        comp, st = [], [s]
        seen.add(s)
        while st:
            x = st.pop()
            comp.append(x)
            for y in adj[x]:
                if y in verts and y not in seen:
                    seen.add(y)
                    st.append(y)
        out.append(comp)
    return out


def chain(root, u):
    X, out = root, []
    while True:
        out.append(X)
        if X.leaf or u in X.S or u not in X.child_of:
            return out
        X = X.children[X.child_of[u]]


# ---------------------------------------------------------------- the tree P_X and its walk
class Walk:
    def __init__(self, PX, parent, adj, rot, r):
        self.P = PX
        self.pnb = {x: [y for y in rot[x] if y in PX and (parent[x] == y or parent.get(y) == x)] for x in PX}
        tour = []          # corners (x, a, b): arrive from a, leave to b
        pos = []
        L = 0
        first = self.pnb[r][0] if self.pnb[r] else None
        if first is None:
            tour, pos = [(r, None, None)], [0]
        else:
            x, came = r, None
            # start: at r, the corner whose outgoing edge is `first`
            ring = self.pnb[r]
            came = ring[(ring.index(first) - 1) % len(ring)]
            start = (r, came, first)
            cur = start
            while True:
                tour.append(cur)
                pos.append(L)
                x, a, b = cur
                L += adj[x][b]
                y = b
                ring = self.pnb[y]
                nb = ring[(ring.index(x) + 1) % len(ring)]
                cur = (y, x, nb)
                if cur == start:
                    break
        self.tour, self.pos, self.L = tour, pos, L
        self.idx = {c: i for i, c in enumerate(tour)}

    def corner_of(self, x, y, rot):
        """Corner of x that holds the edge to y (y off P)."""
        if len(self.pnb[x]) == 0:
            return (x, None, None)
        ring = rot[x]
        k = ring.index(y)
        m = len(ring)
        a = next(ring[(k - j) % m] for j in range(1, m + 1) if ring[(k - j) % m] in self.pnb[x])
        b = next(ring[(k + j) % m] for j in range(1, m + 1) if ring[(k + j) % m] in self.pnb[x])
        if len(self.pnb[x]) == 0:
            return (x, None, None)
        return (x, a, b)

    def wdist(self, i, j):
        d = abs(self.pos[i] - self.pos[j])
        return min(d, self.L - d)


# ---------------------------------------------------------------- one instance
def run(seed, mode='ok'):
    rng = random.Random(seed)
    n, adj, rot = instance(rng)
    r = rng.randrange(n)
    delta = rng.choice([0.0, 0.01, 0.05])
    parent, ell = approx_tree(n, adj, r, delta, rng)
    dG = {v: dijkstra(adj, v) for v in range(n)}
    ecc = {v: max(dG[v].values()) for v in range(n)}
    Dr = ecc[r]
    Dt = max(ell.values())
    check(Dr <= Dt <= (1 + delta) * Dr + 1e-9, 'tree lengths')
    root, bags = decompose(n, adj, parent, rng, leafsize=rng.choice([3, 6, 10]))
    H = max(X.depth for X in bags) + 1
    rho = Dt / rng.choice([4, 8, 16]) / max(1, H // 2)
    noise = rng.choice([0.0, 0.002, 0.01])     # relative error of every SSSP run
    nz = lambda d: d * (1 + noise * rng.random())
    st = dict(bags=len(bags), H=H, centers=0, exact=0, bound=0)

    P = {}        # P_X as a set
    Pi = {}       # portal vertices
    walk = {}
    e = {}        # e[X][v][c]
    tau_hat = {}  # tau_hat[X][v] = list over portal occurrences
    pocc = {}     # portal occurrences of X (indices into the tour)
    level = lambda v: math.floor(ell[v] / rho)
    for X in sorted(bags, key=lambda b: b.depth):
        A = X.par
        PX = set(P[A]) if A else set()
        for s in X.ends:
            PX.update(root_path(parent, s))
        PX.add(r)
        P[X] = PX
        check(X.S <= PX, 'separator inside P_X')
        Wk = Walk(PX, parent, adj, rot, r)
        walk[X] = Wk
        ends = [s for B in chain_up(X) for s in B.ends]
        check(abs(Wk.L - 2 * sum(adj[x][parent[x]] for x in PX if parent[x] is not None)) < 1e-6, 'walk is the Euler tour')
        check(Wk.L <= 2 * sum(ell[s] for s in ends) + 1e-9, 'walk length at most twice the root paths')
        # portals: level crossings, skeleton vertices, tops of components of T[X] on P_X
        new = set()
        for x in PX:
            deg = len(Wk.pnb[x])
            cross = parent[x] is None or level(x) > level(parent[x])
            skel = deg != 2 or x == r
            top = x in X.V and (parent[x] is None or parent[x] not in X.V)
            if mode == 'noskel':
                skel = x == r
            if cross or skel or top:
                new.add(x)
        PiX = (set(Pi[A]) if A else set()) | new
        if X.leaf:
            PiX |= X.inner
        Pi[X] = PiX
        # portal occurrence above each corner, by walking up its side
        T = Wk.tour
        port_idx = [i for i, c in enumerate(T) if c[0] in PiX]
        pocc[X] = port_idx
        up = {}
        for i, (x, a, b) in enumerate(T):
            if x in PiX:
                up[i] = i
                continue
            step = 1 if b == parent[x] else -1
            check(a == parent[x] or b == parent[x], 'degree-2 corner')
            j = i
            while T[j][0] not in PiX:
                j = (j + step) % len(T)
            up[i] = j
            check(Wk.wdist(i, j) < rho, 'portal within rho on the walk')
        # interior I = X off P_X and its first-hit distances
        I = X.V - PX
        check(I <= X.inner, 'interior inside X°')
        dI = {v: dijkstra(adj, v, allowed=I) for v in I}
        occ_edges = {}   # corner index -> list of (y, w)
        for y in I:
            for x, w in adj[y].items():
                if x in PX:
                    check(x in X.V, 'boundary vertex in X')
                    occ_edges.setdefault(Wk.idx[Wk.corner_of(x, y, rot)], []).append((y, w))
        # exact tau at portal occurrences and the computed tau_hat
        tau, th = {}, {}
        tmax = 0
        for v in I:
            f = {}
            for o, lst in occ_edges.items():
                f[o] = min((dI[v][y] + w for (y, w) in lst if y in dI[v]), default=math.inf)
            tau[v] = [min((f[o] + Wk.wdist(o, i) for o in f), default=math.inf) for i in port_idx]
            seg = {}
            for o, val in f.items():
                j = up[o]
                seg[j] = min(seg.get(j, math.inf), nz(val) + Wk.wdist(o, j))
            th[v] = [min((seg[j] + Wk.wdist(j, i) for j in seg), default=math.inf) for i in port_idx]
            tmax = max(tmax, max(t for t in tau[v] if t < math.inf))
        eta = 2 * rho + noise * (tmax + Wk.L)
        for v in I:
            for a, b in zip(tau[v], th[v]):
                check(a - 1e-6 <= b <= a + eta + 1e-6, 'tau <= tau_hat <= tau + eta')
            check(min(tau[v]) <= dG[v][r] + rho + 1e-9, 'tau bounded by d(v,r) + rho')
        tau_hat[X] = th
        # Lemma 1 on random pairs in different children
        if not X.leaf and I:
            Il = list(I)
            for _ in range(30):
                u, v = rng.choice(Il), rng.choice(Il)
                same = X.child_of.get(u) == X.child_of.get(v)
                if same != (mode == 'samechild') or u == v:
                    continue
                fv = {o: min((dI[v][y] + w for (y, w) in lst if y in dI[v]), default=math.inf) for o, lst in occ_edges.items()}
                best = math.inf
                for o in range(len(T)):
                    x = T[o][0]
                    if x in X.V:
                        tv = min((fv[oo] + Wk.wdist(oo, o) for oo in fv), default=math.inf)
                        best = min(best, dG[u][x] + tv)
                check(abs(best - dG[u][v]) < 1e-6, 'Lemma 1 formula')
        # single crossing of exact patterns and counts
        m = len(port_idx)
        if I and m:
            Y = math.ceil(Wk.L / rho) + 2
            g = {v: [t - tau[v][0] for t in tau[v]] for v in I}
            Il = list(I)
            for _ in range(60):
                u, v = rng.choice(Il), rng.choice(Il)
                s = [np.sign(a - b) for a, b in zip(g[u], g[v]) if abs(a - b) > 1e-9]
                ch = sum(1 for k in range(1, len(s)) if s[k] != s[k - 1])
                check(ch <= 1, 'single crossing')
            ex = {tuple(math.floor(x / rho) for x in g[v]) for v in I}
            N = m * Y
            bound = 1 + N + N * (N - 1) // 2
            check(len(ex) <= bound, 'Lemma 4 count')
            ghat = {v: [t - th[v][0] for t in th[v]] for v in I}
            rh = {v: tuple(math.floor(x / rho) for x in ghat[v]) for v in I}
            k0 = math.ceil(2 * eta / rho) + 1
            kap = k0 if mode != 'smallnet' else 0
            centers, assign = [], {}
            left = set(I)
            while left:
                c = min(left, key=lambda v: (rh[v], v))
                centers.append(rh[c])
                for v in list(left):
                    if max(abs(a - b) for a, b in zip(rh[v], rh[c])) <= 2 * kap:
                        assign[v] = len(centers) - 1
                        left.discard(v)
            check(len(centers) <= len(ex), 'centers at most exact patterns')
            st['centers'] = max(st['centers'], len(centers))
            st['exact'] = max(st['exact'], len(ex))
            st['bound'] = max(st['bound'], bound)
            X.tok = (centers, assign, kap)
        X.I = I
        # e-invariant
        eX = {}
        for v in X.V:
            eX[v] = {}
        if A is None:
            for c in PiX:
                dc = dijkstra(adj, c)
                for v in X.V:
                    eX[v][c] = nz(dc[v])
        else:
            for v in X.V:
                for c in Pi[A]:
                    eX[v][c] = e[A][v][c]
            IA = A.I
            for c in PiX - Pi[A]:
                check(c in X.V, 'new portals inside X')
                dc = dijkstra(adj, c, allowed=X.V)
                for v in X.V:
                    best = nz(dc[v]) if v in dc else math.inf
                    for k, ia in enumerate(pocc[A]):
                        cpp = walk[A].tour[ia][0]
                        if v in IA:
                            h = tau_hat[A][v][k]
                        elif v in P[A]:
                            h = tree_dist(parent, ell, v, cpp)
                        else:
                            raise Fail('vertex of X neither interior to A nor on P_A')
                        best = min(best, h + e[A][c][cpp])
                    eX[v][c] = best
        e[X] = eX
        err = noise * 4 * Dt + X.depth * (2 * rho + eta)
        for v in X.V:
            for c in PiX:
                check(dG[v][c] - 1e-6 <= eX[v][c] <= dG[v][c] + err + 1e-6, 'e invariant d=%s e=%s err=%s depth=%s rho=%s eta=%s v_on_PA=%s c_new=%s' % (dG[v][c], eX[v][c], err, X.depth, rho, eta, A is not None and v in P[A], A is not None and c not in Pi[A]))
        X.eta = eta
    # eccentricity estimates
    worst = 0
    for u in range(n):
        Ep = -math.inf
        for X in chain(root, u):
            if u not in X.inner:
                continue
            Ep = max(Ep, max(e[X][u][c] for c in Pi[X]))                       # (a)
            if u in P[X] and not X.leaf:                                       # (b)
                pu = u
                while pu not in Pi[X]:
                    pu = parent[pu]
                Ep = max(Ep, max(e[X][v][pu] for v in X.inner))
            if not X.leaf and u in X.I and hasattr(X, 'tok'):                  # (c)
                centers, assign, kap = X.tok
                Wk = walk[X]
                cu = X.child_of[u]
                for ci, R in enumerate(centers):
                    vs = [v for v in X.I if assign[v] == ci]
                    if mode == 'nochild':
                        adm = vs
                    else:
                        adm = [v for v in vs if X.child_of[v] != cu]
                    if not adm:
                        continue
                    w = max(tau_hat[X][v][0] for v in adm)
                    val = min(e[X][u][Wk.tour[i][0]] + w + rho * R[k] for k, i in enumerate(pocc[X]))
                    Ep = max(Ep, val)
        etam = max(X.eta for X in bags)
        kap = math.ceil(2 * etam / rho) + 1
        errm = noise * 4 * Dt + H * (2 * rho + etam)
        lo = ecc[u] - etam - (2 * kap + 1) * rho - 1e-6
        hi = ecc[u] + (2 * kap + 2) * rho + etam + errm + 1e-6
        check(lo <= Ep, 'Lemma 5 lower bound')
        check(Ep <= hi, 'Lemma 5 upper bound')
        worst = max(worst, (Ep - ecc[u]) / max(1e-9, rho))
    st['n'] = n
    st['slack_rho'] = round(worst, 2)
    return st


def chain_up(X):
    out = []
    while X is not None:
        out.append(X)
        X = X.par
    return out


def tree_dist(parent, ell, a, b):
    A = set(root_path(parent, a))
    x = b
    while x not in A:
        x = parent[x]
    return ell[a] + ell[b] - 2 * ell[x]


def lane(seed, secs, mode='ok'):
    t0 = time.time()
    k = 0
    fails = 0
    agg = dict(centers=0, exact=0, bound=0, H=0)
    while time.time() - t0 < secs:
        s = seed * 100000 + k
        k += 1
        try:
            st = run(s, mode)
            for key in agg:
                agg[key] = max(agg[key], st[key])
        except Fail as ex:
            fails += 1
            if mode == 'ok':
                print('FAIL seed', s, ex)
                raise
    print(mode, 'instances', k, 'fails', fails, 'max', agg)
    return fails


if __name__ == '__main__':
    if sys.argv[1] == 'ctl':
        seed, secs = int(sys.argv[2]), float(sys.argv[3])
        for mode in ('noskel', 'samechild', 'smallnet'):
            f = lane(seed, secs, mode)
            assert f > 0, 'control %s never failed' % mode
        print('controls ok')
    else:
        lane(int(sys.argv[1]), float(sys.argv[2]))
