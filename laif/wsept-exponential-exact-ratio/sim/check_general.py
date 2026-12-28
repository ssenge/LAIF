"""Section 8: Lemma 8 by exact dynamic programming for Erlang jobs, Lemma 9 pathwise, rho_Z for some shapes."""
import itertools
from functools import lru_cache
import numpy as np
from scipy import integrate
from scipy.optimize import minimize_scalar
rng = np.random.default_rng(3)

def list_cost(a, ph, m):
    """Job j is Erlang with ph[j] phases and mean a[j], w_j = a_j; state: frozenset of (job, phases left), next index."""
    n = len(a)
    @lru_cache(None)
    def V(run, nxt):
        while len(run) < m and nxt < n: run, nxt = run | {(nxt, ph[nxt])}, nxt + 1
        if not run: return 0.0
        L = sum(ph[j]/a[j] for j, _ in run); alive = sum(a[j] for j, _ in run) + sum(a[nxt:])
        return (alive + sum(ph[j]/a[j]*V(run - {(j, h)} | ({(j, h-1)} if h > 1 else set()), nxt) for j, h in run))/L
    return V(frozenset(), 0)

def lemma8(a, ph, m):
    N = range(len(a)); v = [a[j]**2/ph[j] for j in N]; best = 0
    for r in range(m + 1):
        for R in itertools.combinations(N, r):
            S = [j for j in N if j not in R]; s = sum(a[j] for j in S)
            best = max(best, s*s/(2*m) + s*sum(a[j] for j in R)/m + sum(a[j]**2 for j in R)
                       + sum(v[j] for j in S)/(2*m) + .5*sum(a[j]**2 - v[j] for j in S))
    return best

def level(x, s):
    x = np.sort(x)
    for k in range(1, len(x) + 1):
        t = (s + x[:k].sum())/k
        if k == len(x) or t <= x[k]: return t

def rho_shape(E2):
    """min over theta of sup over a; E2(theta, a) = E((theta - aZ)^+)^2."""
    A = np.concatenate([[0], np.linspace(.02, 8, 400), np.linspace(8.5, 60, 60)])
    g = lambda th: max((.5 + a + a*a)/(th + a*a - E2(th, a)/2) for a in A)
    r = minimize_scalar(g, bounds=(1.2, 1.6), method="bounded", options=dict(xatol=1e-6)); return r.fun, r.x

if __name__ == "__main__":
    worst = 0
    for _ in range(400):
        m = int(rng.integers(2, 4)); n = int(rng.integers(m, 7)); a = tuple(np.exp(rng.normal(0, 1, n))); ph = tuple(map(int, rng.integers(1, 5, n)))
        worst = max(worst, list_cost(a, ph, m)/lemma8(a, ph, m))
    low = 9
    for _ in range(20000):
        m = int(rng.integers(2, 6)); n = int(rng.integers(m, 12)); p = np.exp(rng.normal(0, 1.5, n)); r = int(rng.integers(0, m + 1))
        M = np.bincount(rng.integers(0, m, n), p, m) if rng.random() < .3 else np.zeros(m)
        if not M.any():
            for q in np.sort(p)[::-1]: M[M.argmin()] += q                # a good schedule
        x = np.concatenate([p[:r], np.zeros(m - r)]); s = p[r:].sum()
        f = .5*(np.maximum(level(x, s), x)**2).sum() if s > 0 else .5*(x**2).sum()
        low = min(low, .5*(M**2).sum()/f)
    print(f"Lemma 8 max cost/bound {worst:.12f}; Lemma 9 pathwise min ratio {low:.9f}"); assert worst < 1 + 1e-10 and low > 1 - 1e-12
    def erl(k):
        def E2(th, a):
            if a == 0: return th*th
            from math import factorial
            y = np.linspace(0, th, 2001); d = k/a
            S = np.exp(-d*y)*sum((d*y)**i/factorial(i) for i in range(k))
            return integrate.simpson(2*(th - y)*(1 - S), x=y)
        return E2
    print("Z = 1      ", rho_shape(lambda th, a: max(th - a, 0)**2), (1 + 2**.5)/2)
    print("Z = U(0,2) ", rho_shape(lambda th, a: th*th if a == 0 else (th**3 - max(th - 2*a, 0)**3)/(6*a)))
    for k in (1, 2, 3, 5): print("Z = Erlang", k, rho_shape(erl(k)))
