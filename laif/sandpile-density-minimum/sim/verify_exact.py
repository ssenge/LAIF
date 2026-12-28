"""Exact rational checks (Fractions) of PROOF.md: local identity, forest formula, p*, and non-monotonicity in one vertex parameter."""
from fractions import Fraction as F
from verify_core import model, geometry, defv
def forest(A):
    n = len(A); comp = list(range(n))
    for u in range(n):
        for v in range(u + 1, n):
            if A[u][v]:
                if A[u][v] > 1 or comp[u] == comp[v]: return False
                a, b = comp[u], comp[v]; comp = [a if c == b else c for c in comp]
    return True
G = {"one vertex": ([[0]], [4]), "interval 4": ([[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]], [1,0,0,1]), "star, sink at leaves": ([[0,1,1,1],[1,0,0,0],[1,0,0,0],[1,0,0,0]], [0,1,2,1]),
     "forest, 2 parts": ([[0,1,0],[1,0,0],[0,0,0]], [2,1,3]), "tree with sink": ([[0,1,0],[1,0,1],[0,1,0]], [1,0,0]), "square 2x2": ([[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]], [2]*4), "triangle, one sink edge": ([[0,1,1],[1,0,1],[1,1,0]], [1,0,0]),
     "double edge": ([[0,2],[2,0]], [1,1]), "triple edge": ([[0,3],[3,0]], [2,0]), "triangle, multi": ([[0,2,1],[2,0,1],[1,1,0]], [1,0,1])}
for name, (A, s) in G.items():
    n = len(s); d, S = geometry(A, s); C = sum(d) - sum(S); un = [F(1, n)] * n; nu2 = [F(2 * (v + 1), n * (n + 1)) for v in range(n)]; out = []
    one = sum(defv(model(A, s, [F(1)] * n, un)[0], d)); tree = C == 0; pstar = 2 * one / C if C else None
    for p in (F(1, 3), F(1, 2), F(9, 10), F(1)):
        mu, X = model(A, s, [p] * n, un); mu2, X2 = model(A, s, [p] * n, nu2, last=True)
        assert mu == mu2 and X == X2 and min(X) >= 0                    # law of the additions and toppling order do not matter
        dv = defv(mu, d); LX = [d[v] * X[v] - sum(A[v][u] * X[u] for u in range(n)) for v in range(n)]
        assert all(dv[v] == p / 2 * (d[v] - S[v]) - LX[v] / 2 for v in range(n))
        assert forest(A) == (max(X) == 0)
        assert sum(dv) <= p * one                                      # stronger inequality, observed only
        if not tree and p < 1 : assert sum(dv) < one
        out.append(str(sum(dv)))
    assert pstar is None or (0 < pstar <= 1 and (pstar == 1) == forest(A))
    print(name, "| forest", forest(A), "| p* =", pstar, "| deficit at 1/3, 1/2, 9/10, 1:", *out, flush=True)
for k in (3, 4, 5):                                                    # vertex-dependent probabilities: vertex 0 (sink edge), vertex 1
    A, s = [[0, k], [k, 0]], [1, 0]; d = [k + 1, k]
    r = [sum(defv(model(A, s, [x, F(9, 10)], [F(1, 2)] * 2)[0], d)) for x in (F(9, 10), F(1))]
    print("k", k, "deficit at p0 = 9/10 and 1 with p1 = 9/10:", *map(float, r), "exact sign", (r[1] > r[0]) - (r[1] < r[0]), flush=True)
assert r[1] < r[0]
print("ALL ASSERTS PASSED")
