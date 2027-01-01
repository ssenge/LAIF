"""Checks for proofs/PROOFS.md: exact small cases (matrix exponentials) and simulations. One core, < 2 min."""
import itertools, math
import numpy as np
from scipy.linalg import expm
from scipy.special import ive
from numba import njit

def path(n): return [(i, i+1) for i in range(n-1)]
def cycle(n): return path(n)+[(n-1, 0)]
def star(n): return [(0, i) for i in range(1, n)]
def complete(n): return list(itertools.combinations(range(n), 2))
def lollipop(n): return complete(n-2)+[(n-3, n-2), (n-2, n-1)]

def adj(n, E):
    A = np.zeros((n, n))
    for a, b in E: A[a, b] = A[b, a] = 1
    return A

def pairQ(n, A, eps, kill=False):
    """Generator of (walk, noisy walk); kill=True: independent pair, diagonal absorbing."""
    Q = np.zeros((n*n, n*n))
    for u in range(n):
        for v in range(n):
            i = u*n+v
            if u == v and kill: continue
            for w in np.flatnonzero(A[u]):
                if u == v:
                    Q[i, w*n+w] += 1-eps; Q[i, w*n+u] += eps; Q[i, u*n+w] += eps
                else: Q[i, w*n+v] += 1
            if u != v:
                for w in np.flatnonzero(A[v]): Q[i, u*n+w] += 1
            Q[i, i] = -Q[i].sum()
    return Q

def qbar(T): return float(ive(0, 2*T)+ive(1, 2*T))   # P(rate (1,1) walk from 1 avoids 0 up to T)
for T in np.geomspace(1e-3, 1e5, 300): assert qbar(T) <= min(1, 1/math.sqrt(T))+1e-12

# 1. overlap identity, bounds, concavity of G, transitive lower bound
for n, E, trans in [(6, path(6), 0), (6, cycle(6), 1), (6, star(6), 0), (6, complete(6), 1), (7, lollipop(7), 0)]:
    A = adj(n, E); diag = np.arange(n)*(n+1); one = np.zeros(n*n); one[diag] = 1; dbar = A.sum()/n
    K = pairQ(n, A, 0, True)
    ts = np.linspace(0, 3, 13); G = np.array([(expm(K*t)@one).sum() for t in ts])
    assert (np.diff(G, 2) <= 1e-9).all() and (G <= n*(1+2*dbar*ts)+1e-9).all()
    for eps in (.05, .3, 1.):
        Q = pairQ(n, A, eps); nu = np.full(n*n, eps); nu[diag] = 1
        assert np.allclose(nu[:, None]*Q, (nu[:, None]*Q).T)
        for T in (.1, 1., 10.):
            u = expm(Q*T)@one; O = u.sum(); g = (expm(K*T)@one).sum(); chi = g/n
            assert abs(O-(n/eps-(1/eps-1)*u[diag].sum())) < 1e-7
            assert n-1e-9 <= O <= min(n/eps, g)+1e-7
            if trans: assert O/g >= 1/(1+eps*chi)-1e-9
print("1 ok: identity, n <= O <= min(n/eps, G), G concave, transitive bound")

# 2. survival of a class: exact voter set chain on subsets
for n, E in [(6, path(6)), (6, star(6)), (6, complete(6)), (7, lollipop(7))]:
    A = adj(n, E); M = 1 << n; Q = np.zeros((M, M))
    for s in range(M):
        for a in range(n):
            for b in np.flatnonzero(A[a]):           # b copies a
                t = s | 1 << int(b) if s >> a & 1 else s & ~(1 << int(b))
                if t != s: Q[s, t] += 1; Q[s, s] -= 1
    for T in (.5, 3., 20.):
        alive = 1-expm(Q*T)[[1 << v for v in range(n)], 0]
        assert (alive <= qbar(T)+1/n+1e-9).all()
print("2 ok: P(class alive) <= P(walk alive)+1/n")

# 3. clique constants: absorption time H_{m-1}/m; game values; overlap alone does not decide signs
for m in (5, 30, 100):
    j = np.arange(1, m); L = np.diag(2.*j*(m-j))
    L[np.arange(m-2), np.arange(1, m-1)] = -(j*(m-j))[:-1]; L[np.arange(1, m-1), np.arange(m-2)] = -(j*(m-j))[1:]
    assert abs(np.linalg.solve(L, np.ones(m-1))[0]-(1/j).sum()/m) < 1e-9
def mean_f(N, p):
    return sum(np.prod([p if x > 0 else 1-p for x in s]) for s in itertools.product((1, -1), repeat=len(N)) if np.dot(N, s) >= 0)
for p in (.2, .5, .7):
    assert abs(mean_f((21, 10, 10), p)-p) < 1e-12 and abs(mean_f((20, 10, 11), p)-(3*p*p-2*p**3)) < 1e-12
assert mean_f((11, 11), .5) == .75 and mean_f((12, 10), .5) == .5
N, N2 = np.array([1000, 1000, 1]), np.array([1, 1, 1000])
c = np.mean([np.sign(N@s)*np.sign(N2@s) for s in map(np.array, itertools.product((1, -1), repeat=3))])
assert c == .5 and N@N2/np.linalg.norm(N)/np.linalg.norm(N2) < .01
print("3 ok: clique formulas; overlap < 0.01 with sign correlation 1/2")

# 4. simulations of the coupled voter models
@njit
def sim(n, src, dst, T, eps, reps, p, seed):
    """Returns magnetizations (S, S') per repetition; spins are +1 with probability p."""
    np.random.seed(seed); out = np.zeros((reps, 2), np.int64); m = len(src)
    for r in range(reps):
        x = np.where(np.random.random(n) < p, 1, -1); y = x.copy()
        for _ in range(np.random.poisson(m*(1+eps)*T)):
            k = np.random.randint(m); z = np.random.random()*(1+eps)
            if z < 1: x[dst[k]] = x[src[k]]
            if z < 1-eps or z >= 1: y[dst[k]] = y[src[k]]
        out[r, 0] = x.sum(); out[r, 1] = y.sum()
    return out
def run(n, E, T, eps, reps, p=.5, seed=1):
    E = np.array(E); return sim(n, np.r_[E[:, 0], E[:, 1]], np.r_[E[:, 1], E[:, 0]], T, eps, reps, p, seed)
def cov(a, b): return np.cov(a, b)[0, 1]

# 4a. cycle, n odd: compare with (2/pi) arcsin(O/G), O and G exact from the difference walk X-X'
def ratio(n, T, eps):
    def gen(r0):
        Q = np.zeros((n, n))
        for i in range(n):
            for j in ((i+1) % n, (i-1) % n): Q[i, j] += r0 if i == 0 else 2
            Q[i, i] = -Q[i].sum()
        return expm(Q*T)[:, 0].sum()
    return gen(2*eps)/gen(0)
n = 301; out = []
for T, eps in [(0, .5), (1, .5), (16, .5), (64, .5), (16, .5), (64, .25)]:
    sims = np.sign(run(n, cycle(n), T, eps, 4000, seed=len(out)+1)).prod(1).mean(); q = ratio(n, T, eps)
    out.append(sims); pred = 2/math.pi*math.asin(min(q, 1))
    print(f"4a cycle n={n} T={T} eps={eps}: E FF' = {sims:.3f}, predicted {pred:.3f}")
    assert abs(sims-pred) < .065
assert out[0] == 1 and out[3] < out[2] < out[1]
# 4b. complete graph: bounded T already decorrelates (scale nT)
r = [np.sign(run(201, complete(201), T, .5, 3000)).prod(1).mean() for T in (.1/201, 20/201)]
print("4b K_201 eps=.5, nT=0.1, 20:", np.round(r, 3)); assert r[0] > .7 and r[1] < .3

# 4c, 4d. clock part Cov(E[f|P], E[f|P^eps]), f = 1{S >= 0}: run with distinct labels, integrate the opinions exactly
@njit
def labels(n, src, dst, T, eps, reps, seed):
    np.random.seed(seed); out = np.zeros((reps, 2, n), np.int64); m = len(src)
    for r in range(reps):
        x = np.arange(n); y = np.arange(n)
        for _ in range(np.random.poisson(m*(1+eps)*T)):
            k = np.random.randint(m); z = np.random.random()*(1+eps)
            if z < 1: x[dst[k]] = x[src[k]]
            if z < 1-eps or z >= 1: y[dst[k]] = y[src[k]]
        for v in range(n): out[r, 0, x[v]] += 1; out[r, 1, y[v]] += 1
    return out
def clock_part(n, E, T, eps, reps, p, seed):
    E = np.array(E); memo = {}
    def g(N):
        k = tuple(sorted(N[N > 0]))
        if k not in memo: memo[k] = mean_f(k, p)
        return memo[k]
    L = labels(n, np.r_[E[:, 0], E[:, 1]], np.r_[E[:, 1], E[:, 0]], T, eps, reps, seed)
    return np.array([[g(a), g(b)] for a, b in L])
def shift(E, k): return [(a+k, b+k) for a, b in E]
# 4c. rule "tie counts as 1", p = 1/2: cliques m, m+1 joined through v
m, eps, reps = 150, .1, 1500
E = complete(m)+shift(complete(m+1), m)+[(0, 2*m+1), (m, 2*m+1)]
o = clock_part(2*m+2, E, 3.5, eps, reps, .5, 5); lim = (1-eps)/(64*(1+eps)); c = cov(o[:, 0], o[:, 1])
print(f"4c tie rule: clock part {c:.4f}, limit {lim:.4f}"); assert abs(c/lim-1) < .25
# 4d. p = .2, n odd: cliques 2m, m, m, v joined to the first and the third
m, p = 70, .2
E = complete(2*m)+shift(complete(m), 2*m)+shift(complete(m), 3*m)+[(0, 2*m), (1, 4*m), (3*m, 4*m)]
o = clock_part(4*m+1, E, 3.5, eps, reps, p, 7); lim = .25*(1-eps)/(1+eps)*(p*(1-p)*(1-2*p))**2; c = cov(o[:, 0], o[:, 1])
print(f"4d p=.2: clock part {c:.5f}, limit {lim:.5f}, Var {cov(o[:,0],o[:,0]):.5f}"); assert c > lim/2
# 4e. same graph as 4c with n odd (cliques m, m), p = 1/2: no clock part, sensitivity holds
m = 100
E = complete(m)+shift(complete(m), m)+[(0, 2*m), (m, 2*m)]
r = np.sign(run(2*m+1, E, 4., .5, 3000, seed=9)).prod(1).mean()
print(f"4e dumbbell n odd, eps=.5: E FF' = {r:.3f}"); assert abs(r) < .12
print("all ok")
