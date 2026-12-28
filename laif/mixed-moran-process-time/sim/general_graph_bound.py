"""Exact check of Theorem 6 on all labelled connected graphs with n <= 4 and random connected graphs with n = 5..7 (r = 1, rational arithmetic).
(a) mu_* >= rho^-(n-1)/n for the stationary law mu of the dual walk; (b) max_S E_S[tau] <= n^2/(8 mu_*^2) (exact 2^n system for n <= 5)."""
import itertools, random
from fractions import Fraction as F

def solve(A, b):
    n = len(A); M = [r[:] + [x] for r, x in zip(A, b)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0); M[c], M[p] = M[p], M[c]
        iv = 1 / M[c][c]; M[c] = [x * iv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                q = M[i][c]; M[i] = [x - q * y for x, y in zip(M[i], M[c])]
    return [r[-1] for r in M]

def connected(n, E):
    adj = {i: set() for i in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    seen, st = {0}, [0]
    while st:
        for w in adj[st.pop()]:
            if w not in seen: seen.add(w); st.append(w)
    return adj if len(seen) == n else None

def check(n, adj, lam):
    mu = 1 - lam; rho = max(lam / mu, mu / lam); d = [len(adj[v]) for v in range(n)]
    P = [[F(0)] * n for _ in range(n)]
    for v in range(n):
        for u in adj[v]: P[v][u] = (lam / d[u] + mu / d[v]) / n
        P[v][v] = 1 - sum(P[v])
    A = [[P[v][u] - (u == v) for v in range(n)] for u in range(n)]; A[-1] = [F(1)] * n
    pi = solve(A, [F(0)] * (n - 1) + [F(1)]); lo = min(pi)
    assert lo > 0 and lo * n * rho ** (n - 1) >= 1
    if n <= 5:
        S = list(range(1, 2 ** n - 1)); ix = {s: i for i, s in enumerate(S)}
        M = [[F(i == j) for j in range(len(S))] for i in range(len(S))]
        for s in S:
            for v in range(n):
                for u in range(n):
                    if u != v and P[v][u]:  # steps are the ordered neighbour pairs; their probabilities add up to 1
                        t = s | 1 << v if s >> u & 1 else s & ~(1 << v)
                        if t in ix: M[ix[s]][ix[t]] -= P[v][u]
        T = max(solve(M, [F(1)] * len(S)))
        assert T <= F(n * n, 8) / lo ** 2
        return T * 8 * lo ** 2 / n ** 2
    return F(0)

random.seed(1); worst = F(0); cnt = 0
lams = [F(1, 20), F(1, 5), F(7, 10)]
for n in (2, 3, 4):
    pairs = list(itertools.combinations(range(n), 2))
    for k in range(n - 1, len(pairs) + 1):
        for E in itertools.combinations(pairs, k):
            adj = connected(n, E)
            if adj:
                for lam in lams: worst = max(worst, check(n, adj, lam)); cnt += 1
for n, reps in ((5, 6), (6, 60), (7, 60)):
    pairs = list(itertools.combinations(range(n), 2)); done = 0
    while done < reps:
        adj = connected(n, [e for e in pairs if random.random() < .5])
        if adj: worst = max(worst, check(n, adj, lams[done % 3])); cnt += 1; done += 1
print("cases", cnt, "largest time/bound", float(worst), "all asserts passed")
