"""Theorem 6: on every connected graph min mu / max mu >= rho^-(n-1) at r=1 (exact fractions, all graphs n<=5 plus random graphs n=7).
Also max_S E[tau] <= 16 n^2/mu_*^2 on all graphs n<=5 (floats)."""
from fractions import Fraction as F
import random
from exact_small import solve
from theorems_small import graphs, Emax
def mu(adj, l):
    n = len(adj); k = lambda v, u: l/len(adj[u])+(1-l)/len(adj[v])
    A = [[F(1)]*n]+[[(k(v, w) if w in adj[v] else F(0)) if v != w else -sum(k(w, u) for u in adj[w]) for v in range(n)] for w in range(1, n)]
    return [x[0] for x in solve(A, [[F(int(i == 0))] for i in range(n)])]
random.seed(2); L = [F(1, 20), F(1, 3), F(1, 2), F(9, 10)]; worst = 0
def rnd(n):
    adj = [set() for _ in range(n)]
    for v in range(1, n): u = random.randrange(v); adj[u].add(v); adj[v].add(u)
    for _ in range(random.randint(0, n)):
        a, b = random.sample(range(n), 2); adj[a].add(b); adj[b].add(a)
    return [sorted(x) for x in adj]
for adj, full in [(g, 1) for n in range(2, 6) for g in graphs(n)]+[(rnd(7), 0) for _ in range(150)]:
    n = len(adj)
    for l in L:
        m = mu(adj, l); assert sum(m) == 1 and min(m) > 0
        rho = max(l/(1-l), (1-l)/l); assert min(m)*rho**(n-1) >= max(m)
        if full: e = Emax(adj, float(l), 1.); worst = max(worst, e*float(min(m))**2/16/n**2); assert e <= 16*n*n/float(min(m))**2
print('ALL ASSERTS PASSED, largest E/bound %.4f' % worst)
