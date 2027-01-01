"""Checks for the main estimate (proofs/PROOFS.md, sections 3 to 5 and 8). Exact small cases, no Monte Carlo except random test vectors (fixed seed)."""
import itertools, math, random
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import expm_multiply
random.seed(1); rng = np.random.default_rng(1)

def g(m, a):                                   # prod_{j<m} (1 + a/j)
    return math.prod(1 + a / j for j in range(1, m))
phi = lambda rho, e: rho / (e - (1 - e) * rho)

# 1. Lemma 5: one-edge inequality, and the two profiles g_alpha (equality) and g_{alpha/2} (strict)
for _ in range(200000):
    e = random.uniform(.01, 1); r, s = [random.uniform(0, .999 / (1 - e) if e < .999 else 50) for _ in "ab"]
    p, q = random.expovariate(.5), random.expovariate(.5)
    lhs = (1-e)*p*q + e*p + e*q - e - p*p/(2*r) - q*q/(2*s)
    assert lhs <= e/2*(phi(r-1, e) + phi(s-1, e)) + 1e-7 * (1 + abs(lhs))
for e in (.01, .1, .3, .5, .9, 1.):
    a = e / (2 - e)
    for k in range(1, 400):
        up, dn = a / k, -a / (a + k - 1)
        assert abs(phi(up, e) + phi(dn, e)) < 1e-9 and g(k, a) >= k**a - 1e-9
        b = a / 2; up, dn = b / k, -b / (b + k - 1)
        assert phi(up, e) + phi(dn, e) <= -1 / (8 * k * k) + 1e-15
print("1 ok: one-edge inequality, profiles")

# 2. Lemma 5 exactly on small graphs: pair chain (A, A') with flags "size m reached" (m = n: fixation) or "alive at T"
def graphs(n):
    yield "path", [(i, i+1) for i in range(n-1)]
    yield "star", [(0, i) for i in range(1, n)]
    yield "K", list(itertools.combinations(range(n), 2))
    yield "kite", [(0,1),(1,2),(0,2)] + [(i, i+1) for i in range(2, n-1)]
def step(A, x, y): return A | 1 << y if A >> x & 1 else A & ~(1 << y)
def pairgen(n, E, e, stop=None):
    N = 1 << n; R, C, V = [], [], []
    fz = lambda A: stop and bin(A).count("1") >= stop     # frozen once size `stop` is reached
    for A in range(N):
        for B in range(N):
            i = A*N + B
            for u, v in E:
                for x, y in ((u, v), (v, u)):
                    a = A if fz(A) else step(A, x, y); b = B if fz(B) else step(B, x, y)
                    for j, w in ((a*N+b, 1-e), (a*N+B, e), (A*N+b, e)):
                        if j != i: R += [i, i]; C += [j, i]; V += [w, -w]
    return sp.csr_matrix((V, (R, C)), shape=(N*N, N*N))
worst = 0
for n in (4, 5):
    for name, E in graphs(n):
        for e in (.2, .6, 1.):
            a = e / (2 - e); N = 1 << n
            size = np.array([bin(x).count("1") for x in range(N)])
            for m in range(2, n + 1):
                Q = pairgen(n, E, e, m); f = (size >= m).astype(float)
                both = expm_multiply(Q * 3., np.outer(f, f).ravel()).reshape(N, N)
                one = expm_multiply(Q * 3., np.outer(f, np.ones(N)).ravel()).reshape(N, N)
                for v in range(n):
                    ratio = both[1 << v, 1 << v] / one[1 << v, 1 << v]
                    worst = max(worst, ratio * g(m, a)); assert ratio <= 1 / g(m, a) + 1e-9
                # event 2: alive at T, size < m throughout (test functions 1 and |A_T|)
                for T in (1., 3.):
                    for h in ((size > 0) & (size < m), size * (size < m)):
                        h = h.astype(float)
                        b2 = expm_multiply(Q * T, np.outer(h, h).ravel()).reshape(N, N)
                        o2 = expm_multiply(Q * T, np.outer(h*h, np.ones(N)).ravel()).reshape(N, N)
                        for v in range(n):
                            x = 1 << v; assert b2[x, x] <= math.exp(-e*T/(8*m*m)) * o2[x, x] + 1e-9
print("2 ok: Lemma 5 on path, star, K_n, kite, n=4,5; max ratio/bound", round(worst, 3))

# 3. Theorem 3: head/tail split, small-ball bound and decoupling, by enumeration
def split(N, L, tau):
    o = sorted(range(len(N)), key=lambda v: (-abs(N[v]), v)); w = [abs(N[v]) for v in o] + [0] * (L + 2)
    s = lambda i: math.sqrt(sum(x*x for x in w[i-1:]))
    for i in range(1, L + 1):
        if w[i-1] <= tau * s(i) + 1e-15: return set(o[:i-1]), s(i), "regular" if s(i) > 0 else "exact"
    return set(o[:L]), s(L + 1), "steep"
n = 12; X = np.array(list(itertools.product((-1, 1), repeat=n))); kinds = {}
for _ in range(400):
    c = random.random()
    def vec():
        N = np.array([random.choice((0, 0, 1, 1, 2, 3)) if c < .4 else
                      random.choice((0, 1)) * int(random.choice((6, 9))**random.randrange(6)) for _ in range(n)], float)
        return N * rng.choice((-1, 1), n)
    N, M = vec(), vec(); L, tau = 4, .45
    (H, s, kd), (K, t, kd2) = split(N, L, tau), split(M, L, tau); kinds[kd] = kinds.get(kd, 0) + 1
    if kd == "regular":
        R = np.array([0 if v in H else N[v] for v in range(n)]); assert max(abs(R)) <= tau*s + 1e-9
        for eta in (.05, .2, .5): assert np.mean(abs(X @ N) <= eta*s) <= .8*eta + 1.12*tau
    if H & K: continue
    a = np.array([0 if v in H or s == 0 else abs(N[v])/s for v in range(n)])
    b = np.array([0 if v in K or t == 0 else abs(M[v])/t for v in range(n)])
    S = [v for v in range(n) if v in H or (v not in K and a[v] >= b[v])]; Sc = [v for v in range(n) if v not in S]
    U, W = X[:, S] @ N[S], X[:, Sc] @ M[Sc]
    assert abs(np.mean(np.sign(U) * np.sign(W))) < 1e-12
    rho = sum(a[v] for v in K) + a @ b
    assert np.mean((X @ N - U)**2) <= rho * s*s + 1e-9
    if kd == "exact": assert np.allclose(U, X @ N)
assert len(kinds) == 3
for _ in range(200):                                   # steep: |S| <= sigma is unlikely
    th, k = .5, random.randrange(2, 7); w = [1.]
    for _ in range(k-1): w.append(w[-1] * th/3 * random.uniform(.3, 1))
    tail = rng.random(6); tail *= th/3 * w[-1] / np.linalg.norm(tail); N = np.array(w + list(tail))
    Y = np.array(list(itertools.product((-1, 1), repeat=len(N))))
    assert np.mean(abs(Y @ N) <= np.linalg.norm(tail)) <= 2.**-k + 16*th*th/9
print("3 ok: split, decoupling, small balls", kinds)

# 4. Boundary facts: |dA| >= delta for 1<=|A|<=delta (simple graphs); E|dA_t| <= |dA_0|(1+2 Delta t)
for _ in range(60):
    n = 6; E = [q for q in itertools.combinations(range(n), 2) if random.random() < .6]
    deg = [sum(v in q for q in E) for v in range(n)]
    N = 1 << n; bd = np.array([sum((A >> u & 1) != (A >> v & 1) for u, v in E) for A in range(N)], float)
    for A in range(1, N):
        if bin(A).count("1") <= min(deg): assert bd[A] >= min(deg)
    if not E: continue
    Q = np.zeros((N, N))
    for A in range(N):
        for u, v in E:
            for x, y in ((u, v), (v, u)): Q[A, step(A, x, y)] += 1; Q[A, A] -= 1
    for t in (.1, 1., 4.): assert (expm_multiply(Q*t, bd) <= bd*(1 + 2*max(deg)*t) + 1e-8).all()
print("4 ok: boundary facts")
