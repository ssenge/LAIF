"""Checks of the signal and variance steps of Theorem 6 on random matrices.
sigma with K heavy and D light eigenvalues (a gap between them) in a random basis, rho = sigma + Delta (traceless),
tau = (rho + sigma)/2. With Phi(x) the sum of squares and mu_x the sum of the D smallest eigenvalues of x,
Gamma = Phi(rho) + Phi(sigma) - 2 Phi(tau), J = mu_rho^2 + mu_sigma^2 - 2 mu_tau^2:
 (1) Gamma - J/D >= ||Delta°_LL||^2/2 - 3 (l + t) ||Delta_HL||^2 / g' - e_rho^2 / D,
 (2) for x in {rho, tau}: ||u_x|| <= sqrt(varpi) + ||x_LL - sigma_LL|| + e_x, u_x = light eigenvalues minus their mean,
 (3) theta(x) = sum lam^3 - Phi^2/mu + (Phi - mu^2/D)^2/mu = (mu/D) sum u^2 + sum u^3, and 0 <= theta <= l_x ||u||^2.
Run: python -I corrected_signal_check.py   (one core, about a minute)"""
import numpy as np

rng = np.random.default_rng(20261208)


def herm(n, s):
    X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return s * (X + X.conj().T) / 2


tested = 0
for trial in range(20000):
    K = int(rng.integers(1, 4)); D = int(rng.integers(2, 8)); d = K + D
    mu = rng.uniform(0.05, 0.5)
    lh = np.sort(rng.dirichlet(np.ones(K))) * (1 - mu)
    ll = rng.dirichlet(np.ones(D) * rng.uniform(0.3, 5)) * mu
    if lh.min() <= ll.max():
        continue
    lam = np.r_[lh, ll]
    U = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))[0]
    sig = (U * lam) @ U.conj().T
    Dl = herm(d, 10 ** rng.uniform(-4, -1)); Dl -= np.trace(Dl) / d * np.eye(d)
    rho = sig + Dl
    if np.linalg.eigvalsh(rho).min() < 0:
        continue
    tau = (rho + sig) / 2
    P, Q = U[:, :K], U[:, K:]
    blocks = lambda x: (P.conj().T @ x @ P, P.conj().T @ x @ Q, Q.conj().T @ x @ Q)
    light = lambda x: np.sort(np.linalg.eigvalsh(x))[:D]
    gaps = []
    for x in (rho, tau):
        H, _, L = blocks(x)
        gaps.append(np.linalg.eigvalsh(H).min() - np.linalg.eigvalsh(L).max())
    g1 = min(gaps)
    if g1 <= 0:
        continue
    G = J = 0.0
    for x, w in ((rho, 1), (sig, 1), (tau, -2)):
        e = light(x); G += w * (e ** 2).sum(); J += w * e.sum() ** 2
    _, dHL, dLL = blocks(Dl)
    Dr = dLL - np.trace(dLL).real / D * np.eye(D)
    t, l = np.linalg.norm(dLL), ll.max()
    e_rho = np.trace(blocks(rho)[2]).real - light(rho).sum()
    rhs = np.linalg.norm(Dr) ** 2 / 2 - 3 * (l + t) * np.linalg.norm(dHL) ** 2 / g1 - e_rho ** 2 / D
    assert G - J / D >= rhs - 1e-12, (trial, G - J / D, rhs)
    varpi = (ll ** 2).sum() - mu ** 2 / D
    for x in (rho, tau):
        e = light(x); u = e - e.mean()
        ex = np.trace(blocks(x)[2]).real - e.sum()
        assert np.linalg.norm(u) <= np.sqrt(varpi) + np.linalg.norm(blocks(x)[2] - blocks(sig)[2]) + ex + 1e-12
        m = e.sum(); th = (e ** 3).sum() - (e ** 2).sum() ** 2 / m + ((e ** 2).sum() - m ** 2 / D) ** 2 / m
        assert abs(th - (m / D * (u ** 2).sum() + (u ** 3).sum())) < 1e-12
        assert -1e-15 <= th <= e.max() * (u ** 2).sum() + 1e-14
    tested += 1
print(f"all asserts passed on {tested} instances")
