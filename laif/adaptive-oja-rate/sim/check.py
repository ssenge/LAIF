"""AdaOja, k=1: exact one-step checks (enumeration) and simulation of the exact rule."""
import itertools, numpy as np
rng = np.random.default_rng(1)

# x_i = +-c_i with independent signs, |x| = 1, eigenvectors e_i, eigenvalues c_i^2
lam = np.array([.6, .25, .15]); c = np.sqrt(lam); d = 3
X = np.array(list(itertools.product([1, -1], repeat=d))) * c
P = np.full(len(X), 1 / len(X))
gap = lam[0] - lam[1]
r2 = (X**2).sum(1)
N = np.einsum('n,n,ni,nj->ij', P, X[:, 0]**2, X, X)[1:, 1:]
M = np.einsum('n,n,ni,nj->ij', P, r2, X, X)
nu, m, s = np.linalg.eigvalsh(N)[0], np.linalg.eigvalsh(M)[0], np.sqrt(M[0, 0])
L = (np.diag(N) / (lam[0] - lam[1:])).sum() / (2 * s)
assert np.linalg.eigvalsh((X.T * P) @ X)[0] >= nu - 1e-12 and m >= nu**2

def step(w, b2, x):                       # the exact rule, batched
    g = x * (x * w).sum(-1, keepdims=True)
    b2 = b2 + (g**2).sum(-1)
    w = w + g / np.sqrt(b2)[..., None]
    return w / np.linalg.norm(w, axis=-1, keepdims=True), b2

# 1. Exact expectations over the 8 atoms: Lemma 1 (expansion), Proposition 3 (global drift), warm drift
K = 64 / gap; cc = nu * gap / 2048
def states(k):
    p = np.concatenate([[0, 1e-6, 1e-4, 1e-3, .01, .03, .1, .5, .9, .99, .9999, 1], rng.random(k)])
    q = rng.normal(size=(len(p), d - 1)); q /= np.linalg.norm(q, axis=1, keepdims=True)
    return np.c_[p, np.sqrt(1 - p**2)[:, None] * q]
W = states(3000)
for b in [2048 / (nu * gap), 1e6, 1e7]:
    h = 1 / b
    w1, b1 = step(W[:, None], np.full((len(W), 1), b * b), X[None])
    Z = 1 / (K * h + W[:, 0]**2) - 1 + K * h
    Z1 = 1 / (K / np.sqrt(b1) + w1[..., 0]**2) - 1 + K / np.sqrt(b1)
    assert (Z >= (W[:, 1:]**2).sum(1) - 1e-12).all()
    rhs = (1 - cc * h) * Z + 100 * h * h
    assert (Z1 @ P <= rhs + 1e-12 * (1 + Z)).all()
for b in [56 / gap, 1e3, 1e4]:
    h = 1 / b
    w1, _ = step(W[:, None], np.full((len(W), 1), b * b), X[None])
    e, e1 = (W[:, 1:]**2).sum(1), (w1[..., 1:]**2).sum(-1)
    z = W @ X.T
    for i in range(d):
        xi = 2 * W[:, [i]] * z * (X[:, i] - W[:, [i]] * z)
        q = X[:, i]**2 * z**2 - W[:, [i]]**2 * r2 * z**2
        R = w1[..., i]**2 - W[:, [i]]**2 - h * xi - h * h * (q - 2 * z**2 * xi)
        assert (abs(R) <= 35 * h**3 + 1e-14).all()
    warm = e <= .5
    assert (e1 @ P <= (1 - gap * h) * e + 6 * h * h + 1e-14)[warm].all()
print('one-step checks ok')

def run(w0, b0, n, T, draw, marks, avg=False):
    w = np.tile(np.asarray(w0, float), (T, 1)); w /= np.linalg.norm(w, axis=1, keepdims=True)
    b2 = np.full(T, b0**2); out = {}; S = np.zeros_like(w)
    for t in range(1, n + 1):
        if avg and t > n // 2: S += w
        w, b2 = step(w, b2, draw(T))
        if t in marks: out[t] = (w[:, 1:]**2).sum(1)
    return out, S
signs = lambda T: rng.choice([-1., 1.], size=(T, d)) * c

# 2. Theorem B: sqrt(n) E err -> L, also from a start orthogonal to v1 and for tiny b0
print('L =', round(L, 4))
for w0, b0 in [([1, 0, 0], 1.), ([0, 1, 0], 1e-3), ([0, 0, 1], 10.)]:
    o, _ = run(w0, b0, 32000, 2000, signs, {2000, 8000, 32000})
    v = {t: np.sqrt(t) * e.mean() for t, e in o.items()}
    print(w0, b0, {t: round(x, 4) for t, x in v.items()}, 'P(err>=L/2sqrt n)=', (o[32000] >= L / 2 / np.sqrt(32000)).mean())
    assert abs(v[32000] / L - 1) < .12
    assert (o[32000] >= L / 2 / np.sqrt(32000)).mean() > .3

# 3. Theorem A: warm start (e0 = 1/4, b0 = 56/gap); the bound is far from tight
b0 = 56 / gap
o, _ = run([np.sqrt(.75), .5, 0], b0, 32000, 500, signs, {1000, 32000})
for n, e in o.items():
    B = .25 * np.exp(-2 * gap * (np.sqrt(b0**2 + n) - b0)) + 49 / (gap * lam[0]**2 * np.sqrt(b0**2 + n))
    print('warm', n, e.mean(), '<=', B); assert e.mean() <= B

# 4. Theorem D: suffix average has error O(1/n)
for n in [2000, 8000, 32000]:
    o, S = run([0, 1, 0], 1., n, 1000, signs, {n}, True)
    ea = (S[:, 1:]**2).sum(1) / (S**2).sum(1)
    print('average', n, 'n*err', round(n * ea.mean(), 3), ' last iterate n*err', round(n * o[n].mean(), 2))
    assert n * ea.mean() < 20

# 5. Theorem C: V = 0, d = 2, x = v1*.9 w.p. 1/2, v2*.7 w.p. 1/2: log(err)/sqrt n -> -4 gap/s
A2 = np.array([[.9, 0], [0, .7]]); l = np.array([.81, .49]) / 2; s2 = np.sqrt(.9**4 / 2)
T = 400; n = 40000; b2 = np.ones(T); lw = np.zeros((T, 2))      # log |W_i|, exact in this case
for t in range(n):
    k = rng.integers(0, 2, T); a = np.where(k == 0, .81, .49)
    nn = lw - lw.max(1, keepdims=True); u = np.exp(2 * nn); u /= u.sum(1, keepdims=True)
    b2 += a * a * u[np.arange(T), k] / 1.0
    lw[np.arange(T), k] += np.log1p(a / np.sqrt(b2))
q = 2 * (lw[:, 1] - lw[:, 0]) / np.sqrt(n)
print('V=0:', q.mean(), 'limit', -4 * (l[0] - l[1]) / s2); assert abs(q.mean() / (-4 * (l[0] - l[1]) / s2) - 1) < .1
print('ALL OK')
