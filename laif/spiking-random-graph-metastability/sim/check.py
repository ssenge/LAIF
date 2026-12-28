"""Checks. Binary Galves-Loecherbach model, total leakage gamma, on G(N,p)."""
import numpy as np, scipy.linalg as sl, scipy.sparse as sp, scipy.sparse.linalg as sla
rng = np.random.default_rng(127)

def er(N, p):
    A = np.triu(rng.random((N, N)) < p, 1); return A | A.T

def gen(A, g, dual):
    """Exact generator on subsets (bitmasks), forward or dual, and the maps used."""
    N = len(A); X = np.arange(1 << N); nb = [int(sum(1 << j for j in np.flatnonzero(A[i]))) for i in range(N)]
    Q = sp.csr_matrix((1 << N, 1 << N)); one = np.ones(1 << N)
    for i in range(N):
        bit = 1 << i; off = X & ~bit
        spike = off | np.where(X & nb[i], bit, 0) if dual else np.where(X & bit, off | nb[i], X)
        for r, Y in ((1., spike), (g, off)):
            Q = Q + sp.csr_matrix((r * one, (X, Y)), (1 << N, 1 << N)) - r * sp.identity(1 << N)
    return Q.tocsr()

# 1. duality: P(xi^A_t meets B) = P(zeta^B_t meets A), all A, B, exactly
N = 7; X = np.arange(1 << N); meet = (X[:, None] & X[None, :]) != 0
for p, g in ((.3, .5), (.6, 1.), (1., 2.)):
    A = er(N, p); t = 1.7
    F = sl.expm(t * gen(A, g, False).toarray()) @ meet          # [A,B]
    G = sl.expm(t * gen(A, g, True).toarray()) @ meet           # [B,A]
    assert abs(F - G.T).max() < 1e-10
print("1 duality exact on 3 graphs, all pairs (A,B): ok")

# 2. identity of Lemma 7: (d/dt + L)M = (e1 rho/a + e0 rho/b) M
for _ in range(300):
    N, g = 9, rng.uniform(.1, 5); A = er(N, rng.uniform(.05, .6)); s = 1/(1+g); v = 1-s; rho = rng.uniform(.01, .99)
    z = rng.random(N) < rng.uniform(.05, .9); n = z.sum(); hit = (A & z).any(1)
    a, b = v*(1-rho), v+s*rho; M = lambda k, a=a, b=b: a**k * b**(N-k)
    LM = sum(g*(M(n-1)-M(n))*z[i] + (M(n - z[i] + hit[i]) - M(n)) for i in range(N))
    r2 = lambda h: M(n, v*(1-rho*np.exp((1+g)*h)), v+s*rho*np.exp((1+g)*h))
    dt = (r2(1e-5)-r2(-1e-5))/2e-5
    rhs = ((z & ~hit).sum()*rho/a + (~z & ~hit).sum()*rho/b)*M(n)
    assert abs(LM+dt-rhs) < 1e-5*(1+abs(LM)+abs(dt))
print("2 supermartingale identity, 300 random states: ok")

# 3. exact mean extinction time, upper bound of Theorem 1, closeness to the exponential law
g = 1.; s = .5; v = .5
print("3 N, p, log E tau^V / (N log 2), sup_t |P(tau>tE)-e^-t|")
for p in (1., .6):
    prev = 9
    for N in (4, 6, 8, 10):
        A = er(N, p); Q = gen(A, g, False)[1:, 1:]
        m = sla.spsolve(-Q.tocsc(), np.ones((1 << N)-1)); E = m[-1]
        assert m.max() <= E*(1+1e-9) and E <= 4*s*np.log(N)*v**-N
        P = sl.expm(Q.toarray()*E/20); w = np.ones(len(m)); d = 0
        for k in range(1, 101):
            w = P @ w; d = max(d, abs(w[-1]-np.exp(-k/20)))
        print("  ", N, p, round(np.log(E)/(N*np.log(2)), 3), round(d, 4))
        if p == 1: assert d < prev; prev = d
    assert d < .06

# 4. core size and expansion on samples: |V\H| <= N exp(-d/12)
for N, d in ((3000, 20), (3000, 40), (3000, 100)):
    A = er(N, d/N); H = np.ones(N, bool)
    while True:
        bad = H & (A[:, H].sum(1) < d/4)
        if not bad.any(): break
        H &= ~bad
    assert (~H).sum() <= N*np.exp(-d/12)
    print("4 N,d,|V-H|,bound", N, d, (~H).sum(), round(N*np.exp(-d/12), 1))

# 5. same clocks: a copy from k active neurons is extinct or equal to the full copy after a short time
def couple(nb, N, g, k, T):
    x = np.zeros(N, bool); x[rng.choice(N, k, False)] = True; y = np.ones(N, bool); t = 0
    while t < T:
        for i, sp_ in zip(rng.integers(N, size=N), rng.random(N) < 1/(1+g)):
            for z in (x, y):
                if z[i]:
                    z[i] = False
                    if sp_: z[nb[i]] = True
            t += rng.exponential(1/(N*(1+g)))
        if not x.any(): return 0, t, y.mean()
        if (x == y).all(): return 1, t, y.mean()
    return 2, t, y.mean()
for N, d, k, R in ((600, 60, 1, 300), (600, 60, 4, 300), (600, 600*.5, 1, 300), (2000, 5, 10, 40)):
    A = er(N, d/N); nb = [np.flatnonzero(r) for r in A]
    r = [couple(nb, N, 1., k, 60) for _ in range(R)]; o = np.array([q[0] for q in r])
    assert (o != 2).all()
    pi = (o == 1).mean(); print("5 N,d,k: survived", N, d, k, round(pi, 3), "1-v^k =", 1-.5**k, "max time", round(max(q[1] for q in r), 1))
    if d >= 60: assert abs(pi-(1-.5**k)) < 4*np.sqrt(.25/R)+2/d
print("all checks passed")
