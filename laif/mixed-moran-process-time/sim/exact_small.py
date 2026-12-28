"""Exact (Fraction) check of the lambda-mixed Moran process at r=1 on ALL trees with n<=6.
The one-step law is built literally from the definition in arXiv 2511.18252v3, Sec. 2.1
(Bd with prob. lam: parent u uniform, child place v uniform in N(u); dB with prob. 1-lam: v uniform, parent u uniform in N(v)).
Checked against the independently built dual (two lineages, pair chain):
 A. sum_t P(xi_t(x) != xi_t(y)) from the 2^n-state process  ==  same sum from the pair chain, every S0, every pair x,y
 B. max_{x,y} U(x,y) <= E[T] <= sum_{edges} U(x,y)
 C. fixation probability of S0 == pi(S0)/pi(V), pi(v)/pi(u) = (lam d_u+(1-lam) d_v)/(lam d_v+(1-lam) d_u)
"""
from fractions import Fraction as F
from itertools import combinations, product
import sys

def solve(A, B):
    n, m = len(A), len(B[0])
    M = [A[i][:] + B[i][:] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        iv = 1 / M[c][c]
        M[c] = [x * iv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b if b else a for a, b in zip(M[i], M[c])]
    return [row[n:] for row in M]

def trees(n):
    """all trees up to isomorphism (small n): Pruefer codes, deduplicated by a canonical form"""
    def canon(adj):
        def rec(v, p): return '(' + ''.join(sorted(rec(w, v) for w in adj[v] if w != p)) + ')'
        return min(rec(v, -1) for v in range(n))
    seen = {}
    for code in product(range(n), repeat=n - 2):
        deg = [1 + code.count(v) for v in range(n)]
        d, E = deg[:], []
        for c in code:
            l = min(v for v in range(n) if d[v] == 1)
            E.append((l, c)); d[l] -= 1; d[c] -= 1
        E.append(tuple(v for v in range(n) if d[v] == 1))
        adj = [[] for _ in range(n)]
        for a, b in E: adj[a].append(b); adj[b].append(a)
        seen.setdefault(canon(adj), adj)
    return list(seen.values())

def events(adj, lam):
    """(prob, parent u, replaced v) straight from the definition"""
    n = len(adj); ev = []
    for u in range(n):
        for v in adj[u]: ev.append((lam * F(1, n) * F(1, len(adj[u])), u, v))        # Bd
    for v in range(n):
        for u in adj[v]: ev.append(((1 - lam) * F(1, n) * F(1, len(adj[v])), u, v))  # dB
    assert sum(e[0] for e in ev) == 1
    return ev

def check(adj, lam):
    n = len(adj); ev = events(adj, lam); full = (1 << n) - 1
    pairs = list(combinations(range(n), 2))
    # actual process
    S = range(1, full); ix = {s: i for i, s in enumerate(S)}
    A = [[F(0)] * len(ix) for _ in ix]; B = []
    for s in S:
        i = ix[s]; A[i][i] += 1; fx = F(0)
        for p, u, v in ev:
            t = s | (1 << v) if s >> u & 1 else s & ~(1 << v)
            if t == full: fx += p
            elif t: A[i][ix[t]] -= p
        B.append([F(1), fx] + [F((s >> x ^ s >> y) & 1) for x, y in pairs])
    X = solve(A, B)
    # dual: pair chain; both lineages use the SAME event (they are not independent)
    pix = {p: i for i, p in enumerate(pairs)}
    C = [[F(0)] * len(pairs) for _ in pairs]
    for (x, y), i in pix.items():
        C[i][i] += 1
        for p, u, v in ev:
            a, b = (u if x == v else x), (u if y == v else y)
            if a != b: C[i][pix[min(a, b), max(a, b)]] -= p
    D = solve(C, [[F((s >> x ^ s >> y) & 1) for s in S] for x, y in pairs])
    pi = [None] * n; pi[0] = F(1); st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if pi[v] is None:
                a, b = len(adj[u]), len(adj[v])
                pi[v] = pi[u] * (lam * a + (1 - lam) * b) / (lam * b + (1 - lam) * a); st.append(v)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    for s in S:
        i = ix[s]; T, fx, U = X[i][0], X[i][1], X[i][2:]
        assert U == [D[j][i] for j in range(len(pairs))]                             # A
        assert max(U) <= T <= sum(U[pix[e]] for e in edges)                          # B
        assert fx == sum(pi[v] for v in range(n) if s >> v & 1) / sum(pi)            # C
    return max(x[0] for x in X)

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for n in range(3, N + 1):
        for adj in trees(n):
            out = [check(adj, lam) for lam in (F(0), F(1, 10), F(1, 2), F(2, 3), F(1))]
            print(n, sorted(map(len, adj), reverse=True), [round(float(x), 2) for x in out], flush=True)
    print('ALL ASSERTS PASSED up to n =', N)
