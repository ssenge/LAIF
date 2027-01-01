"""Checks for proofs/PROOFS.md: exact profiles, one-step MGF inequality, exact stationary variances, small simulation."""
from fractions import Fraction as F
import numpy as np
rng = np.random.default_rng(1)

def ladder(N):                       # path 0..N-1 joined to a ladder with N rungs
    E = [(i, i+1) for i in range(N)]
    a = lambda i: N+i; b = lambda i: 2*N+i
    return 3*N, E+[(a(i), b(i)) for i in range(N)]+[(f(i), f(i+1)) for f in (a, b) for i in range(N-1)]
def lollipop(N, k):
    return N+k, [(i, i+1) for i in range(N)]+[(N+i, N+j) for i in range(k) for j in range(i)]
def caterpillar(K):                  # spine 0..3K, inner degrees 2,3,4,2,3,4,...
    E = [(i, i+1) for i in range(3*K)]; n = 3*K+1
    for i in range(3*K+1):
        for _ in range(1 if i in (0, 3*K) else i % 3): E.append((i, n)); n += 1
    return n, E
def rand_graph(n, q):
    return n, sorted({(int(rng.integers(i)), i) for i in range(1, n)} |
                     {(i, j) for j in range(n) for i in range(j) if rng.random() < q})
def deg(n, E):
    d = np.zeros(n, int)
    for u, v in E: d[u] += 1; d[v] += 1
    return d
def probs(n, E, model):
    d = deg(n, E)
    return np.array([1/len(E) if model == 'E' else (1/d[u]+1/d[v])/n for u, v in E])
def setup(n, E, p):
    B = np.zeros((len(E), n))
    for k, (u, v) in enumerate(E): B[k, u] = 1; B[k, v] = -1
    L = B.T@(p[:, None]*B); Lp = np.linalg.pinv(L, rcond=1e-12)
    pi = np.abs(B).T@p/2; y1 = Lp@(2*(pi-1/n))
    dg = np.diag(Lp); R = dg[:, None]+dg[None]-2*Lp
    return B, L, Lp, pi, y1, R

def exact_residual(n, E, y, model):  # exact check of L y = rhs, Fractions
    d = deg(n, E); r = [F(0)]*n
    for u, v in E:
        c = F(1) if model == 'E' else F(1, int(d[u]))+F(1, int(d[v]))
        r[u] += c*(y[u]-y[v]); r[v] += c*(y[v]-y[u])
    rhs = [F(int(d[v]))-F(2*len(E), n) for v in range(n)]
    if model == 'V':
        rhs = [F(-1)]*n
        for u, v in E: rhs[u] += F(1, int(d[v])); rhs[v] += F(1, int(d[u]))
    assert r == rhs

# 1. lower-bound families
for N in (2, 3, 10, 60):
    n, E = ladder(N); y = setup(n, E, probs(n, E, 'E'))[4]
    assert max(deg(n, E)) <= 3 and len(E) == 4*N-2
    assert abs(y[N-1]-y[0]-(n*n-9)/27) < 1e-6*n*n
for N, k in ((8, 4), (20, 9), (40, 40)):
    n, E = lollipop(N, k); y = setup(n, E, probs(n, E, 'E'))[4]
    assert abs(y[N-1]-y[0]-(N-1)*(1+N*k*(k-3)/(2*n))) < 1e-6*n**3
    if k*k >= n: assert np.ptp(y) >= n*len(E)/64
for K in (1, 2, 10, 40):
    n, E = caterpillar(K); d = deg(n, E); p = probs(n, E, 'V')
    assert n == 6*K+3 and max(d) == 4 and abs(p.min()-7/(12*n)) < 1e-12
    y = {0: F(0)}                    # closed form on trees, checked exactly
    adj = [[] for _ in range(n)]
    for u, v in E: adj[u].append(v); adj[v].append(u)
    st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in y: y[v] = y[u]+F(int(d[v]-d[u]), int(d[u]+d[v])); st.append(v)
    exact_residual(n, E, y, 'V'); assert y[3*K]-y[0] == F(n-3, 630)

# 2. upper bounds on the profile
for _ in range(150):
    n, E = rand_graph(int(rng.integers(3, 40)), rng.choice([0, .03, .1, .5])); d = deg(n, E)
    _, _, _, _, y, R = setup(n, E, probs(n, E, 'V'))
    assert np.ptp(y) <= 1.5**.5*n and R.max() <= 1.5*n*n+1e-6
    assert max(abs(y[u]-y[v]) for u, v in E) <= (max(d)*n/2)**.5+1e-9
    _, _, _, _, y, R = setup(n, E, probs(n, E, 'E'))
    assert np.ptp(y) <= 2*R.max()+1e-9 <= 2*n*len(E)

# 3. one-step MGF inequality (Lemma 5), rules A and B
worst = -9
for _ in range(3000):
    n, E = rand_graph(int(rng.integers(3, 14)), .2); p = probs(n, E, rng.choice(['E', 'V']))
    if rng.random() < .3: p = p*rng.exponential(size=len(E)); p /= p.sum()
    B, L, Lp, pi, y1, R = setup(n, E, p); beta = rng.choice([1, .5, .1]); rule = rng.choice(['A', 'B'])
    m = int(rng.choice([1, 5, 100])); sg = pi.max() if rule == 'A' else m/n
    r = np.array([R[u, v] for u, v in E]); D = np.abs(B@y1).max() if rule == 'A' else 0
    Lam = 1+sg*r.max()+D
    th = rng.normal(size=n)*(rng.random(n) < rng.choice([.3, 1])); 
    if rng.random() < .3: th = np.zeros(n); i, j = rng.choice(n, 2, replace=False); th[i] = 1; th[j] = -1
    th -= th.mean()
    if np.abs(th).sum() < 1e-9: continue
    th *= rng.choice([1, .1])/(8*Lam*np.abs(th).sum())
    Phi = lambda x: (4*sg*x@Lp@x+4*(1+sg*r.max()+D*D)*x@x)/beta
    Y = []
    for k, (u, v) in enumerate(E):
        de = th[u]-th[v]; x = th-beta/2*de*B[k]
        N = (th[u]+th[v])/2-de*(B[k]@y1)/2+de*de/4 if rule == 'A' else sg*th@th+de*de/8
        Y.append(N+Phi(x)-Phi(th))
    Y = np.array(Y); assert Y.max() <= 1; val = (p@np.expm1(Y))/(th@th); worst = max(worst, val); assert val <= 1e-12
print('MGF: largest normalised excess', worst)

# 4. exact stationary covariance (beta=1 and .5, divisible load, half to each endpoint / m=1 uniform token)
def cov(n, E, p, B, h, beta, rule):
    M = np.zeros((n*n, n*n)); Q = np.zeros((n, n)); J = np.ones((n, n))/n
    for k in range(len(E)):
        A = np.eye(n)-beta/2*np.outer(B[k], B[k]); M += p[k]*np.kron(A, A)
        Q += p[k]*(np.outer(h[k], h[k]) if rule == 'A' else A@(np.eye(n)-J)@A/n)
    return np.linalg.lstsq(np.eye(n*n)-M+np.kron(J, J), Q.ravel(), rcond=None)[0].reshape(n, n)
for _ in range(40):
    n, E = rand_graph(int(rng.integers(3, 12)), rng.choice([0, .2])); p = probs(n, E, rng.choice(['E', 'V']))
    B, L, Lp, pi, y1, R = setup(n, E, p); r = np.array([R[u, v] for u, v in E]); D = np.abs(B@y1).max()
    for beta in (1, .5):
        h = np.abs(B)/2-1/n-B*(B@y1)[:, None]/2
        assert np.abs(p@h).max() < 1e-9
        for rule in 'AB':
            C = cov(n, E, p, B, h, beta, rule); dg = np.diag(C); V = dg[:, None]+dg[None]-2*C
            o = ~np.eye(n, dtype=bool); s = pi.max() if rule == 'A' else 1/n
            DD = D if rule == 'A' else 0
            lo = (pi.min()*R/2-.5-D*D)/beta if rule == 'A' else (R-2)/(n*beta)
            up = 2*(4*s*R+8*(1+s*r.max()+DD*DD))/beta
            assert (V >= lo-1e-7)[o].all() and (V <= up+1e-7)[o].all()

# 5. simulation of the source's discrete process with unbiased rounding, beta=1, model V, and uniform arrivals
n, E = 7, [(0, i) for i in range(1, 7)]; p = probs(n, E, 'V'); T = 400000   # star: centre minus leaf = 5/7
for rule in 'AB':
    x = [0]*n; acc = np.zeros(n); g = 0; cnt = 0
    es = rng.choice(len(E), T, p=p); cs = rng.random((T, 2)); us = rng.integers(n, size=T)
    for t in range(T):
        u, v = E[es[t]]
        x[(u if cs[t, 0] < .5 else v) if rule == 'A' else us[t]] += 1
        s = x[u]+x[v]; h = s//2; o = s-2*h; f = cs[t, 1] < .5
        x[u] = h+(o if f else 0); x[v] = h+(0 if f else o)
        if t > T//4 and t % 50 == 0:
            a = np.array(x); acc += a-a.mean(); g += np.ptp(a); cnt += 1
    diff = (acc[0]-acc[1:].mean())/cnt; want = 5/7 if rule == 'A' else 0
    print('star, rule', rule, 'mean centre-leaf', diff, 'predicted', want, 'mean gap', g/cnt); assert abs(diff-want) < .05
n, E = ladder(8); x = np.zeros(n); acc = 0; c = 0
for t, k in enumerate(rng.integers(len(E), size=300000)):
    u, v = E[k]; x[u] = x[v] = (x[u]+x[v]+1)/2
    if t > 50000 and t % 20 == 0: acc += x[7]-x[0]; c += 1
print('model E ladder n', n, 'mean difference', acc/c, 'predicted', (n*n-9)/27); assert abs(acc/c/((n*n-9)/27)-1) < .1
print('all asserts passed')
