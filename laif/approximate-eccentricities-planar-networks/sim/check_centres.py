"""Centres with additive error (Section 3) on boundary distance functions of random planar grids."""
import math, random
from check_packing import grid, bfs
rng = random.Random(7)

def run(tau, portals, rho, C=1):
    V = range(len(tau))
    def node(i, j):
        """height, centre vectors, centre of each vertex for portals i..j"""
        if i == j:
            return 0, [[0]], [0] * len(tau), 1
        k = (i + j) // 2
        g1, E1, a1, c1 = node(i, k); g2, E2, a2, c2 = node(k + 1, j)
        g = max(g1, g2) + 1
        t = lambda v: [tau[v][portals[l]] - tau[v][portals[i]] for l in range(i, j + 1)]
        def vec(v):
            d = (tau[v][portals[k + 1]] - tau[v][portals[i]]) // rho * rho
            return E1[a1[v]] + [d + x for x in E2[a2[v]]]
        q = math.ceil(C * (1 + ((portals[j] - portals[i]) / rho) ** 2))
        E, a, U, phases = [], [None] * len(tau), list(V), 0
        while U:
            phases += 1
            new = [vec(z) for z in rng.sample(U, min(q, len(U)))]
            for v in U:
                tv = t(v)
                for c, e in enumerate(new):
                    if max(abs(x - y) for x, y in zip(tv, e)) <= 3 * g * rho:
                        a[v] = len(E) + c; break
            E += new; U = [v for v in U if a[v] is None]
        assert all(max(abs(x - y) for x, y in zip(t(v), E[a[v]])) <= 3 * g * rho for v in V)
        return g, E, a, max(phases, c1, c2)
    return node(0, len(portals) - 1)

if __name__ == '__main__':
    for n, p, rho in ((16, .6, 2), (16, 1, 3), (24, .6, 3), (24, .8, 4), (30, 1, 5), (30, .6, 1), (30, 1, 1), (40, .8, 1)):
        adj, cyc = grid(n, n, p, rng); K = len(cyc)
        ds = [bfs(adj, c) for c in cyc]
        tau = [[d[v] for d in ds] for v in adj if v in ds[0]]
        portals = [0]
        for o in range(K):
            if o - portals[-1] > rho: portals.append(o)
        g, E, a, ph = run(tau, portals, rho)
        al = 3 * g * rho
        for v in range(len(tau)):
            w = max(tau[u][0] for u in range(len(tau)) if a[u] == a[v])
            top = max((u for u in range(len(tau)) if a[u] == a[v]), key=lambda u: tau[u][0])
            for i, o in enumerate(portals):
                assert w + E[a[v]][i] >= tau[v][o] - al and w + E[a[v]][i] <= tau[top][o] + al
        print('grid', n, 'K', K, 'rho', rho, 'portals', len(portals), 'height', g, 'vertices', len(tau), 'centres in use', len(set(a)), 'max phases', ph)
