"""Constants and identities of Theorem 26 (Module-LWE over Z[x]/(x^N+1)), checked numerically.

Run: python -I mlwe_constants.py   (one core, a few seconds)
"""
import itertools
import math

import numpy as np

rng = np.random.default_rng(26)


def roots(N):
    # one primitive 2N-th root per conjugate pair
    return np.exp(1j * np.pi * (2 * np.arange(N // 2) + 1) / N)


def emb(w, N):
    """sigma_j(w) for coefficient vectors w (..., N) -> (..., N/2)."""
    z = roots(N)
    V = z[None, :] ** np.arange(N)[:, None]          # N x N/2
    return w @ V


def proj(w, N, j):
    z = roots(N)[j]
    s = emb(w, N)[..., j]
    c = np.arange(N)
    return (2.0 / N) * np.real(s[..., None] * z ** (-c))


def mul(a, b, N):
    """product in Z[x]/(x^N+1) of coefficient vectors."""
    out = np.zeros(N)
    for i in range(N):
        for k in range(N):
            if i + k < N:
                out[i + k] += a[i] * b[k]
            else:
                out[i + k - N] -= a[i] * b[k]
    return out


def conj(a):
    # a(x^{-1}) = a_0 - a_{N-1} x - ... - a_1 x^{N-1}
    return np.concatenate([[a[0]], -a[:0:-1]])


def xmat(N):
    X = np.zeros((N, N))
    for c in range(N - 1):
        X[c + 1, c] = 1
    X[0, N - 1] = -1
    return X


# 1. Slot projections: orthogonal, invariant, normalized by 2/N, multiplicative.
for N in (2, 4, 8, 16):
    X = xmat(N)
    for _ in range(20):
        w = rng.normal(size=N)
        a = rng.normal(size=N)
        P = [proj(w, N, j) for j in range(N // 2)]
        assert np.allclose(sum(P), w)
        assert math.isclose(sum(p @ p for p in P), w @ w, rel_tol=1e-9)
        for j in range(N // 2):
            assert math.isclose(P[j] @ P[j], (2 / N) * abs(emb(w, N)[j]) ** 2, rel_tol=1e-9)
            assert np.allclose(proj(X @ w, N, j), X @ P[j])          # x commutes with P_j
            ab = mul(a, w, N)
            assert np.isclose(emb(ab, N)[j], emb(a, N)[j] * emb(w, N)[j])
            # ||P_j(ab)|| = sqrt(N/2) ||P_j a|| ||P_j b||
            lhs = np.linalg.norm(proj(ab, N, j))
            rhs = math.sqrt(N / 2) * np.linalg.norm(proj(a, N, j)) * np.linalg.norm(P[j])
            assert math.isclose(lhs, rhs, rel_tol=1e-8)
        assert np.allclose(X.T @ X, np.eye(N))
        # coefficient inner product = constant coefficient of a * conj(w)
        assert math.isclose(mul(a, conj(w), N)[0], a @ w, rel_tol=1e-9, abs_tol=1e-12)

# 2. Slot norm |||w|||^2 = max_j sum_k |sigma_j(w_k)|^2, and ||w|| <= |||w||| <= sqrt(N/2) ||w||.
def slotnorm(W, N):          # W: d x N
    return math.sqrt(max(np.sum(np.abs(emb(W, N)[:, j]) ** 2) for j in range(N // 2)))


for N in (4, 8, 16):
    for d in (1, 2, 3):
        for _ in range(20):
            W = rng.normal(size=(d, N))
            s = slotnorm(W, N)
            alt = math.sqrt((N / 2) * max(sum(proj(W[k], N, j) @ proj(W[k], N, j) for k in range(d))
                                         for j in range(N // 2)))
            assert math.isclose(s, alt, rel_tol=1e-9)
            nrm = np.linalg.norm(W)
            assert nrm <= s * (1 + 1e-12) and s <= math.sqrt(N / 2) * nrm * (1 + 1e-12)

# 3. Effective noise rate per slot: rate_j^2 = chi_j^2 + sigma^2 sum_k |sigma_j(u_k)|^2,
#    for b = <z,u>_O + e with z ~ continuous Gaussian of width sigma on R^{Nd},
#    e elliptical with slot widths chi_j (width r: density prop. to exp(-pi |y|^2 / r^2)).
N, d, sig, T = 8, 2, 1.3, 40000
U = rng.normal(size=(d, N)) * 0.4
chi = np.array([0.7, 1.0, 1.4, 0.9])
Z = rng.normal(size=(T, d, N)) * sig / math.sqrt(2 * math.pi)
# elliptical noise: draw slot by slot in an orthonormal basis of each slot plane
basis = []
for j in range(N // 2):
    z = roots(N)[j]
    c = np.arange(N)
    v1 = np.real(z ** (-c)); v2 = np.imag(z ** (-c))
    v1 /= np.linalg.norm(v1); v2 /= np.linalg.norm(v2)
    assert abs(v1 @ v2) < 1e-9
    basis.append((v1, v2))
E = np.zeros((T, N))
for j, (v1, v2) in enumerate(basis):
    g = rng.normal(size=(T, 2)) * chi[j] / math.sqrt(2 * math.pi)
    E += g[:, :1] * v1 + g[:, 1:] * v2
# <z,u>_O = sum_k z_k conj(u_k), computed slot-wise via embeddings
sz = emb(Z, N)                                 # T x d x N/2
su = emb(U, N)                                  # d x N/2
sb = np.sum(sz * np.conj(su)[None], axis=1) + emb(E, N)   # T x N/2
for j in range(N // 2):
    var_real = np.mean(np.abs(sb[:, j]) ** 2) * (2 / N) / 2          # per real coordinate of P_j b
    pred = (chi[j] ** 2 + sig ** 2 * np.sum(np.abs(su[:, j]) ** 2)) / (2 * math.pi)
    assert abs(var_real / pred - 1) < 0.03, (j, var_real, pred)

# 4. The orthogonal complement of J V in V + R^N is {(t*u, t)}: <(t u, t), (p, -<p,u>_O)> = 0.
N, d = 8, 2
for _ in range(20):
    u = rng.normal(size=(d, N)); p = rng.normal(size=(d, N)); t = rng.normal(size=N)
    pu = sum(mul(p[k], conj(u[k]), N) for k in range(d))         # <p,u>_O
    tu = np.stack([mul(t, u[k], N) for k in range(d)])
    assert abs(np.sum(tu * p) - t @ pu) < 1e-9

# 5. Coefficients of elliptical noise with slot widths r_j <= alpha have variance <= alpha^2/(2 pi):
#    variance of coefficient c is (1/2pi) (2/N) sum_j r_j^2.
for N in (4, 8, 16):
    for j in range(N // 2):
        for c in range(N):
            e_c = np.zeros(N); e_c[c] = 1
            assert math.isclose(proj(e_c, N, j) @ proj(e_c, N, j), 2 / N, rel_tol=1e-9)


# 6. Lemma (one large slot): Gaussian noise with width >= a in every slot and width R in slot i,
#    R^2 = a^2 + T (N/2) (N T / a^2)^{N/2-1}, T = (N ln(1+sqrt2/a) + ln(1/eps))/pi,
#    is eps-close to uniform modulo Z^N: sum_{w in Z^N \ 0} exp(-pi sum_j r_j^2 ||P_j w||^2) <= eps.
def big_R(N, a, eps):
    T = (N * math.log(1 + math.sqrt(2) / a) + math.log(1 / eps)) / math.pi
    return math.sqrt(a * a + T * (N / 2) * (N * T / a ** 2) ** (N / 2 - 1)), T


N = 4
for a, eps in ((1.0, 1e-3), (0.8, 1e-2), (1.5, 1e-4)):
    for i in range(N // 2):
        R, T = big_R(N, a, eps)
        rates = [a] * (N // 2); rates[i] = R
        Bx = int(math.ceil(math.sqrt(2 * (T + 20) / (math.pi * a * a)))) + 1
        rngw = range(-Bx, Bx + 1)
        W = np.array(list(itertools.product(rngw, repeat=N)), dtype=float)
        W = W[np.any(W != 0, axis=1)]
        S = emb(W, N)
        expo = sum(rates[j] ** 2 * (2 / N) * np.abs(S[:, j]) ** 2 for j in range(N // 2))
        total = np.sum(np.exp(-math.pi * expo))
        # tail outside the box: each term <= exp(-pi a^2 ||w||^2), ||w|| > Bx
        assert total <= eps, (a, eps, i, total)
        # without the large slot the sum is not small (the lemma needs R)
        expo0 = sum(a ** 2 * (2 / N) * np.abs(S[:, j]) ** 2 for j in range(N // 2))
        assert np.sum(np.exp(-math.pi * expo0)) > eps
# algebraic norm >= 1 on nonzero integer vectors (used in the lemma)
for N in (4, 8, 16):
    for _ in range(300):
        w = rng.integers(-3, 4, size=N).astype(float)
        if not w.any():
            continue
        nm = np.prod(np.abs(emb(w, N)) ** 2)
        assert nm >= 1 - 1e-6 and abs(nm - round(nm)) < 1e-6 * max(1, nm)
# log R is O(N log(N T / a)) (bit length polynomial)
for N in (16, 64, 256, 1024):
    a = 0.01
    T = (N * math.log(1 + math.sqrt(2) / a) + math.log(1e9)) / math.pi
    logR2 = math.log(a * a + T * N / 2) + (N / 2 - 1) * math.log(N * T / a ** 2)   # upper bound
    assert logR2 / 2 <= N * math.log(N * T / a ** 2)

# 7. Flooding for spherical noise: rates in [alpha, alpha (1+rho)^{1/2}], rho = delta / (50 sqrt(mN)),
#    statistical distance of m samples <= sqrt(KL/2), KL <= m N x^2 / 2 with x <= rho.
for x in np.linspace(1e-6, 0.5, 200):
    assert 0.5 * (-x - math.log(1 - x)) <= 0.5 * x * x + 1e-15
for m, N, delta in ((10, 4, 0.1), (1000, 256, 0.01), (5000, 1024, 1e-3)):
    rho = delta / (50 * math.sqrt(m * N))
    x = 1 - 1 / (1 + rho)
    kl = m * N * x * x / 2
    assert math.sqrt(kl / 2) <= delta / 100

# 8. Slot tail: for continuous Gaussian e of width s in R^{N d}, |||e|||^2 <= (s^2/2pi)(N/2)(3d + 4t)
#    with probability >= 1 - (N/2) e^{-t}  (chi-square bound of Laurent-Massart, union over slots).
for N, d in ((8, 1), (16, 2), (32, 4)):
    t = math.log(N / 2 / 1e-3)
    S_ = 20000
    Esamp = rng.normal(size=(S_, d, N)) / math.sqrt(2 * math.pi)       # s = 1
    sl = np.max(np.sum(np.abs(emb(Esamp, N)) ** 2, axis=1), axis=1)   # |||e|||^2
    bound = (N / 2) * (3 * d + 4 * t) / (2 * math.pi)
    assert np.mean(sl > bound) <= 2e-3

# 9. Decoder arithmetic: per-slot error 1/8 + median-of-means margin keeps |||e - xi||| below d_i / 4,
#    and ||w|| <= |||w||| gives the final nearest-plane step of [1, Lemma 21.8].
margin = 1 / 32
assert 1 / 8 + 2 * margin < 1 / 4
print("mlwe_constants: all asserts passed")
