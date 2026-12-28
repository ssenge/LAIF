"""Exact checks on random small instances: Lemma 2, Theorem 3 and rho(m) <= rho*, against the best preemptive policy."""
import itertools, sys
from functools import lru_cache
import numpy as np
from scipy.integrate import solve_ivp
RHO = 1.2442203207367888

def list_cost(a, w, m):
    """Exact expected cost of list scheduling in index order, and the law of R (running set after the last start)."""
    n = len(a); law = {}
    @lru_cache(None)
    def V(run, nxt):
        while len(run) < m and nxt < n: run, nxt = run | {nxt}, nxt + 1
        if not run: return 0.0
        L = sum(1/a[j] for j in run); alive = sum(w[j] for j in run) + sum(w[nxt:])
        return (alive + sum(V(run - {j}, nxt)/a[j] for j in run))/L
    def walk(run, nxt, p):
        while len(run) < m and nxt < n: run, nxt = run | {nxt}, nxt + 1
        if nxt == n: law[run] = law.get(run, 0) + p; return
        L = sum(1/a[j] for j in run)
        for j in run: walk(run - {j}, nxt, p/a[j]/L)
    walk(frozenset(), 0, 1.0)
    return V(frozenset(), 0), law

def opt_preemptive(a, w, m):
    @lru_cache(None)
    def V(A):
        if not A: return 0.0
        return min((sum(w[j] for j in A) + sum(V(A - {j})/a[j] for j in Q))/sum(1/a[j] for j in Q)
                   for r in range(1, min(m, len(A)) + 1) for Q in itertools.combinations(A, r))
    return V(frozenset(range(len(a))))

def F(b, s, m):
    """E f(X, s): (m-|B|) F_B' = z + b(B) + sum_{j in B} (F_{B-j} - F_B)/b_j, F_B(0) = q(B); |B| = m is algebraic."""
    b = [x for x in b if x > 0]; r = len(b)
    if s == 0: return sum(x*x for x in b)
    subs = [B for B in range(1 << r) if bin(B).count("1") < m]
    mem = {B: [j for j in range(r) if B >> j & 1] for B in range(1 << r)}
    idx = {B: i for i, B in enumerate(subs)}
    def rhs(z, y):
        return [(z + sum(b[j] + (y[idx[B ^ (1 << j)]] - y[idx[B]])/b[j] for j in mem[B]))/(m - len(mem[B])) for B in subs]
    y = solve_ivp(rhs, (0, s), [sum(b[j]**2 for j in mem[B]) for B in subs], rtol=1e-10, atol=1e-12, method="DOP853").y[:, -1]
    full = (1 << r) - 1
    if r < m: return y[idx[full]]
    return (s + sum(b) + sum(y[idx[full ^ (1 << j)]]/b[j] for j in range(r)))/sum(1/x for x in b)

if __name__ == "__main__":
    rng = np.random.default_rng(1); worst = 1; gap = 1e9; err = 0; worstw = 1
    for it in range(int(sys.argv[1]) if len(sys.argv) > 1 else 60):
        m = int(rng.integers(2, 4)); n = int(rng.integers(m + 1, 7)); a = tuple(np.exp(rng.normal(0, 1.2, n)))
        if it % 2: a = tuple(sorted(a))
        C, law = list_cost(a, a, m); O = opt_preemptive(a, a, m); N = range(n)
        c = lambda R: (lambda s: (s*s + 2*s*sum(a[j] for j in R) + sum(a[j]**2 for j in N if j not in R))/(2*m)
                       + sum(a[j]**2 for j in R))(sum(a[j] for j in N if j not in R))
        err = max(err, abs(sum(p*c(R) for R, p in law.items())/C - 1))                      # Lemma 2
        for r in range(m + 1):
            for R in itertools.combinations(N, r):
                S = [j for j in N if j not in R]
                phi = F([a[j] for j in R], sum(a[j] for j in S), m) + sum(a[j]**2 for j in S)/(2*m)
                gap = min(gap, O/phi)                                                       # Theorem 3
        worst = max(worst, C/O)
        w = np.exp(rng.normal(0, 1, n))*a; order = sorted(N, key=lambda j: -w[j]/a[j])      # general weights
        aa, ww = tuple(a[j] for j in order), tuple(w[j] for j in order)
        worstw = max(worstw, list_cost(aa, ww, m)[0]/opt_preemptive(aa, ww, m))
    print(f"Lemma 2 max rel. error {err:.1e}; Theorem 3 min OPT/Phi {gap:.12f}; max ratio equal {worst:.5f}, general {worstw:.5f}")
    assert err < 1e-10 and gap > 1 - 1e-8 and max(worst, worstw) < RHO
