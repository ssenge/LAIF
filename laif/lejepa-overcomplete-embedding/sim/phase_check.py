"""Checks for the over-complete phase picture (10 Dec 2026).
(1) Theorem K: Monte Carlo alignment of whitened encoders vs the Ky Fan bound 2(M - top-M Mehler eigenvalues):
    the linear top-M encoder attains it; whitened random polynomial encoders lie above it; the Hermite (z, quadratic)
    encoder in a no-nuisance world attains its bound.
(2) Theorem Q: N = 1, M = 2 digit-interleaving encoders (exact N(0, I_2) law): readout error delta and alignment L
    against (M - N)(1 + rho^2 delta/(N(1 - rho^2)))^{-N/(M-N)}."""
import numpy as np, itertools
from scipy.stats import norm
rng = np.random.default_rng(0); S = 400_000
def views(rhos):
    x = rng.normal(size=(S, len(rhos))); r = np.array(rhos)
    return x, r * x + np.sqrt(1 - r**2) * rng.normal(size=x.shape)
def top_eigs(rhos, M, deg=3):
    ev = [np.prod([r**k for r, k in zip(rhos, ks)]) for ks in itertools.product(range(deg + 1), repeat=len(rhos)) if 0 < sum(ks) <= deg]
    return np.sort(ev)[::-1][:M]
def whiten(F, Fp):
    mu = F.mean(0); C = np.cov(F.T); W = np.linalg.inv(np.linalg.cholesky(C)).T
    return (F - mu) @ W, (Fp - mu) @ W
# (1a) world with nuisance: latent 0.9, 0.9; nuisance 0.92, 0.5, 0.3; M = 3 (rho_(M) = 0.9 > 0.92^2: linear optimum)
rhos = [0.9, 0.9, 0.92, 0.5, 0.3]; M = 3; x, xp = views(rhos)
bound = 2 * (M - top_eigs(rhos, M).sum())
order = np.argsort(rhos)[::-1][:M]; L_lin = np.mean(np.sum((xp[:, order] - x[:, order])**2, 1))
assert abs(L_lin - bound) < 0.006, (L_lin, bound)
for _ in range(20):
    P = rng.normal(size=(len(rhos) + 3, M)); feats = lambda y: np.c_[y, y[:, :3]**2 - 1] @ P
    h, hp = whiten(feats(x), feats(xp)); assert np.mean(np.sum((hp - h)**2, 1)) >= bound - 0.01
print(f"(1a) bound {bound:.4f}, linear top-M encoder {L_lin:.4f}; 20 random whitened encoders above")
# (1c) nuisance 0.95 > sqrt(0.9): its Hermite feature (x^2 - 1)/sqrt 2 (eigenvalue 0.9025) displaces a latent coordinate
rhos = [0.9, 0.9, 0.95]; M = 3; x, xp = views(rhos)
F = lambda y: np.c_[y[:, 2], y[:, 0], (y[:, 2]**2 - 1) / np.sqrt(2)]
L_h = np.mean(np.sum((F(xp) - F(x))**2, 1)); L_l = np.mean(np.sum((xp - x)**2, 1)); b = 2 * (M - top_eigs(rhos, M).sum())
assert abs(L_h - b) < 0.006 and L_l - L_h > 0.003, (L_h, L_l, b)
print(f"(1c) nuisance Hermite encoder {L_h:.4f} = bound {b:.4f} < linear {L_l:.4f}: a latent coordinate is dropped")
# (1b) no nuisance, N = 1, M = 2: optimum (z, (z^2 - 1)/sqrt 2) with loss 2(1 - rho) + 2(1 - rho^2)
rho = 0.9; x, xp = views([rho]); z, zp = x[:, 0], xp[:, 0]
h = np.c_[z, (z**2 - 1) / np.sqrt(2)]; hp = np.c_[zp, (zp**2 - 1) / np.sqrt(2)]
Lh = np.mean(np.sum((hp - h)**2, 1)); b = 2 * (2 - top_eigs([rho], 2).sum())
assert abs(Lh - b) < 0.01 and abs(b - (2 * (1 - rho) + 2 * (1 - rho**2))) < 1e-12
print(f"(1b) Hermite encoder {Lh:.4f} = bound {b:.4f} (z read out exactly, law not Gaussian)")
# (2) digit interleaving, N = 1, M = 2
def interleave(U, k, nb=40):
    bits = np.floor(U[:, None] * 2.0**np.arange(1, nb + 1)) % 2
    lead, rest = bits[:, :k], bits[:, k:]
    ub = np.c_[lead, rest[:, 0::2]]; vb = rest[:, 1::2]
    tou = lambda B: (B * 2.0**-np.arange(1, B.shape[1] + 1)).sum(1) + 2.0**-(B.shape[1] + 1)
    return norm.ppf(tou(ub)), norm.ppf(tou(vb))
for rho in (0.999, 0.99999):
    x, xp = views([rho]); U, Up = norm.cdf(x[:, 0]), norm.cdf(xp[:, 0])
    for k in (2, 4, 6, 8):
        u, v = interleave(U, k); up, vp = interleave(Up, k)
        a = np.dot(u, x[:, 0]) / np.dot(u, u); delta = np.mean((a * u - x[:, 0])**2)
        L = np.mean((up - u)**2 + (vp - v)**2)
        bnd = 1 * (1 + rho**2 * delta / (1 - rho**2))**-1.0
        assert L >= bnd * 0.97, (rho, k, L, bnd)
        print(f"(2) rho {rho}, k {k}: delta {delta:.2e}, L {L:.3e}, bound {bnd:.3e}")
print("all checks passed")
