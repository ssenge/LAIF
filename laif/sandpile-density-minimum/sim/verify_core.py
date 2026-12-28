"""Exact rational checks (Fractions) of PROOF.md: local identity, forest formula, p*, and non-monotonicity in one vertex parameter."""
from fractions import Fraction as F
from bundle import law
def solve(rows, rhs):
    """Sparse Gauss-Jordan; rows = list of dicts, rhs = list of lists."""
    n = len(rows); rows = [dict(r) for r in rows]; rhs = [list(b) for b in rhs]; cols = [set() for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r: cols[j].add(i)
    left = set(range(n)); piv = {}
    for _ in range(n):
        i = min(left, key=lambda i: len(rows[i])); left.discard(i)
        j = min((j for j in rows[i] if j not in piv), key=lambda j: len(cols[j])); piv[j] = i
        a = rows[i][j]; rows[i] = {k: v / a for k, v in rows[i].items()}; rhs[i] = [b / a for b in rhs[i]]
        for k in list(cols[j]):
            if k == i: continue
            f = rows[k][j]
            for c, v in rows[i].items():
                w = rows[k].get(c, 0) - f * v
                if w: rows[k][c] = w; cols[c].add(k)
                elif c in rows[k]: del rows[k][c]; cols[c].discard(k)
            rhs[k] = [b - f * a for a, b in zip(rhs[i], rhs[k])]
    return [rhs[piv[j]] for j in range(n)]
def model(A, s, ps, nu, last=False, weight=None):
    """ps = toppling probability per vertex, nu = addition law. Returns stationary law and X_x = 2 E sum p_v (h_v - d_v) after an addition at x,
    or E sum weight(h, v) over the topplings when weight is given. Default order: smallest unstable vertex first."""
    n = len(s); d = [sum(A[v]) + s[v] for v in range(n)]; L = [law(A, s, [[p] * (n + 1) for p in ps], v) for v in range(n)]
    for l in L: assert sum(q for _, q in l) == 1
    st = tuple(x - 1 for x in d); idx = {st: 0}; todo = [st]; T = []
    pick = (lambda u: u[-1]) if last else (lambda u: u[0])
    while todo:
        h = todo.pop(); un = [v for v in range(n) if h[v] >= d[v]]
        nx = [(tuple(a + b for a, b in zip(h, c)), q) for c, q in L[pick(un)]] if un else [(tuple(x + (u == w) for u, x in enumerate(h)), nu[w]) for w in range(n)]
        for g, q in nx:
            if g not in idx: idx[g] = len(idx); todo.append(g)
            T.append((idx[h], idx[g], q))
    N = len(idx); hs = list(idx); stable = [all(a < b for a, b in zip(h, d)) for h in hs]
    M = [{i: F(-1)} for i in range(N)]
    for i, j, q in T: M[j][i] = M[j].get(i, 0) + q
    M[0] = {i: F(1) for i in range(N) if stable[i]}                    # one balance equation replaced by normalisation
    M = [{k: v for k, v in r.items() if v} for r in M]
    pi = [x[0] for x in solve(M, [[F(i == 0)] for i in range(N)])]; mu = {hs[i]: pi[i] for i in range(N) if stable[i] and pi[i]}
    E = [{i: F(1)} for i in range(N)]; b = [[F(0)] for _ in range(N)]  # expected weighted excess until stable
    for i, j, q in T:
        if not stable[i]: E[i][j] = E[i].get(j, 0) - q
    E = [{k: v for k, v in r.items() if v} for r in E]
    for i, h in enumerate(hs):
        if not stable[i]: v = pick([v for v in range(n) if h[v] >= d[v]]); b[i][0] = F(weight(h, v)) if weight else 2 * ps[v] * (h[v] - d[v])
    e = solve(E, b)
    return mu, [sum(w * e[idx[tuple(a + (u == x) for u, a in enumerate(h))]][0] for h, w in mu.items()) for x in range(n)]
def geometry(A, s):
    n = len(s); d = [sum(A[v]) + s[v] for v in range(n)]
    Lap = [{u: F(d[v] if u == v else -A[v][u]) for u in range(n) if u == v or A[v][u]} for v in range(n)]
    g = solve(Lap, [[F(i == j) for j in range(n)] for i in range(n)])
    S = [sum(A[v][u] * (g[v][v] + g[u][u] - 2 * g[u][v]) for u in range(n)) + s[v] * g[v][v] for v in range(n)]
    return d, S
def defv(mu, d): return [d[v] - 1 - sum(w * h[v] for h, w in mu.items()) for v in range(len(d))]
