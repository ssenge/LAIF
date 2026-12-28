"""PROOF.md, Section 7 (r near 1), check from the exact definition in 60-digit arithmetic.
Tree T_m; H = expected hitting time of v_{3m-2} (solved from L H = -1, not from the closed formula); C = true max increment; s, eps as in 7.2/7.3.
For random and structured M inside U: drift of phi = sum_M w under the TRUE law Q_M must be <= 0, for mutants at r in {1+eps, 1, 1/(1+eps), 0.3} and
for residents at r in {1+eps, 1/(1+eps), 4}.  Also (7.2) and the one-sided drift of 7.5."""
import random
from mpmath import mp, mpf, log, exp
mp.dps = 60
def run(abc, m, l, trials=150):
    l = mpf(l); mu = 1-l; f = lambda a, b: (l*a+mu*b)/(l*b+mu*a)
    a, b, c = abc; g = f(a, b)*f(b, c)*f(c, a); D = [a, b, c]
    if g < 1: D = [c, b, a]; g = 1/g
    dg = [D[i % 3] for i in range(3*m)]
    # vertices: side*(i) spine index, leaves; build adjacency
    V = {}; adj = {}
    def new(): i = len(adj); adj[i] = []; return i
    def edge(x, y): adj[x].append(y); adj[y].append(x)
    side = {}; idx = {}
    sp = {+1: [new() for _ in dg], -1: [new() for _ in dg]}
    edge(sp[1][0], sp[-1][0])
    for q in (1, -1):
        for i in range(3*m):
            side[sp[q][i]] = q; idx[sp[q][i]] = i
            if i: edge(sp[q][i-1], sp[q][i])
        for i in range(3*m):
            for _ in range(dg[i]-(2 if i < 3*m-1 else 1)): x = new(); edge(x, sp[q][i]); side[x] = q; idx[x] = i
    n = len(adj); deg = {v: len(adj[v]) for v in adj}
    assert n == 2*m*(a+b+c-3)+2 and all(deg[sp[q][i]] == dg[i] for q in (1, -1) for i in range(3*m))
    k = lambda v, u: l/deg[u]+mu/deg[v]
    pi = {sp[1][0]: mpf(1)}; st = [sp[1][0]]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in pi: pi[v] = pi[u]*k(u, v)/k(v, u); st.append(v)
    G = g**(m-1); x = sp[1][3*m-3]; assert abs(pi[x]/G-1) < mpf(10)**-40
    K = {v for v in adj if idx[v] >= 3*m-3}; U = [v for v in adj if v not in K]
    # H from the recursion LH=-1 along the spine, reflecting at v_1
    H = {v: mpf(0) for v in K}; inc = []
    for i in range(3*m-3):                                     # e_i = H(v_i)-H(v_{i+1}); LH=-1 at v_i, leaves give 1/k(leaf,v)
        v = sp[1][i]; lv = [y for y in adj[v] if deg[y] == 1]
        s_ = 1+sum(k(v, y)/k(y, v) for y in lv)+(k(v, sp[1][i-1])*inc[-1] if i else 0)
        inc.append(s_/k(v, sp[1][i+1]))
    for q in (1, -1):
        for i in range(3*m-4, -1, -1):
            v = sp[q][i]; H[v] = H[sp[q][i+1]]+inc[i]
            for y in adj[v]:
                if deg[y] == 1: H[y] = H[v]+1/k(y, v)
    for u in U: assert abs(sum(k(u, v)*(H[v]-H[u]) for v in adj[u])+1) < mpf(10)**-35
    Dl = max(deg.values()); C = max([mpf(1)]+[abs(H[u]-H[v]) for u in U for v in adj[u]])
    s = min(1/(3*C*C*Dl), log(g)/(6*C)); eps = min(mpf(1), s/(6*Dl)); w = {v: pi[v]*exp(s*H[v]) for v in adj}
    assert w[sp[1][0]] <= g**(mpf(m)/2)
    def drift(M, r, mut, R=None):
        """n * E[change of w-weight of the type 'mut'], M = set of that type, mutants have fitness r; R: count only this side"""
        mt = (lambda v: v in M) if mut else (lambda v: v not in M); fit = {v: r if mt(v) else mpf(1) for v in adj}
        F = sum(fit.values()); tot = mpf(0)
        for u in M:
            for v in adj[u]:
                if v in M: continue
                Q = lambda p, q_: l*fit[p]/F/deg[p]+mu*fit[p]/n/sum(fit[y] for y in adj[q_])
                if R is None or side[v] == R: tot += w[v]*Q(u, v)
                if R is None or side[u] == R: tot -= w[u]*Q(v, u)
        return n*tot
    worst = -mpf(1)
    for T in range(trials):
        p = random.random(); M = {v for v in U if random.random() < p} if T % 3 else {v for v in U if side[v] == 1 and idx[v] < random.randint(1, 3*m-3)}
        if T % 7 == 0: M = {random.choice(U)}
        if not M: continue
        W = sum(w[v] for v in M)
        for r, mut in ((1+eps, 1), (mpf(1), 1), (1/(1+eps), 1), (mpf('0.3'), 1), (1+eps, 0), (1/(1+eps), 0), (mpf(4), 0)):
            d = drift(M, r, mut)/W; worst = max(worst, d); assert d <= 0, (abc, m, l, r, mut, d)
        # 7.5: arbitrary set on the other side, one-sided weight
        M2 = {v for v in M if side[v] == 1} | {v for v in adj if side[v] == -1 and random.random() < .7}
        for r, mut in ((1+eps, 1), (1/(1+eps), 0)): assert drift(M2, r, mut, 1) <= 2*w[sp[1][0]]
    print(abc, 'm', m, 'n', n, 'lam', float(l), 'g %.5f' % float(g), 'C %.3g s %.3g eps %.3g' % tuple(map(float, (C, s, eps))), 'worst n*drift/phi %.3g' % float(worst), flush=True)
random.seed(1)
for abc, m in (((2, 3, 4), 3), ((2, 3, 4), 6), ((2, 5, 12), 3), ((3, 4, 7), 4)):
    for l in ('0.02', '0.2113', '0.45', '0.55', '0.8', '0.98'): run(abc, m, l, 60)
print('ALL ASSERTS PASSED')
