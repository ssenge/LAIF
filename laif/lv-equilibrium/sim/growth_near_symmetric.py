"""Finite-S and synthetic checks for growth-near-symmetric.md (K below the limit, where solutions stay bounded)."""
import numpy as np
from math import erf, exp, pi, sqrt
rng = np.random.default_rng(1)

def sim(S, g, kap, T, dt=0.02, every=50):
    A, Bm = rng.standard_normal((2, S, S)) / sqrt(S)
    a, b = sqrt((1 + g) / 2), sqrt((1 - g) / 2)
    G = a * (A + A.T) / sqrt(2) + b * (A - A.T) * 1 / sqrt(2) if g == 1 else a * (A + A.T) / sqrt(2) + b * (Bm - Bm.T) / sqrt(2)
    K = (1 + kap) * sqrt(2) / (1 + g)
    x0 = rng.uniform(.5, 1.5, S); lx = np.log(x0); X = np.zeros(S); Xs, ts = [], []
    f = lambda l: 1 - np.exp(l) + K * (G @ np.exp(l))
    n = int(T / dt)
    for i in range(1, n + 1):
        k1 = f(lx); l2 = lx + dt * k1; k2 = f(l2)
        X += dt * (np.exp(lx) + np.exp(l2)) / 2; lx = lx + dt * (k1 + k2) / 2
        if np.exp(2 * lx).mean() > 1e3: break
        if i % every == 0: Xs.append(X.copy()); ts.append(i * dt)
    return np.array(ts), np.array(Xs), G, K

for g, kap, T in [(1., -.05, 300), (1., -.15, 300), (.9, -.05, 300), (.5, -.05, 300)]:
    t, X, G, K = sim(1200, g, kap, T)
    S = X.shape[1]; C = X @ X.T / S; Q = X @ (G @ X.T) / S      # Q(s,t) = B(s,t)+g B(t,s)
    N = X.mean(1); V = X - t[:, None] - K * (X @ G.T); phi = X @ V.T / S
    I = np.concatenate([[t[0] * N[0] / 2], t[0] * N[0] / 2 + np.cumsum((N[1:] + N[:-1]) / 2 * np.diff(t))])
    J = I / t**2
    m = t > 100
    if g < 1:
        B = (Q - g * Q.T) / (1 - g * g); sym = B + B.T
        # circulation D = E x Z - E X z = d/du[B(u,t)-B(t,u)] at u=t
        Dl = np.array([(B[i+1, i] - B[i, i+1]) for i in range(len(t) - 1)]); circ = np.concatenate([[0], np.cumsum(Dl)])
        print("  min B/(ss) %.4f" % (B / np.sqrt(np.outer(C.diagonal(), C.diagonal())))[np.ix_(m, m)].min())
    else: sym = (Q + Q.T) / 2; circ = 0 * t
    s = np.sqrt(C.diagonal())
    gap = (2 * C - np.outer(t, N) - np.outer(N, t) - K * (1 + g) * sym) / np.outer(s, s)
    err = (phi.diagonal() - (t * N - 2 * I + K * (1 - g) * circ)) / s**2
    print(f"g={g} kap={kap} tmax={t[-1]:.0f} u=sig/t {s[-1]/t[-1]:.2f}; identity error/sig^2 max {abs(err[m]).max():.4f}, last {err[-1]:.4f};"
          f" min cone gap {gap[np.ix_(m,m)].min():.4f}; min increment of J {np.diff(J[m]).min():.5f}; J range {J[m].min():.3f}..{J[m].max():.3f}")

# growth bound and superharmonic weight for nonnegative kernels (Lemma 2): random cone + random causal W
worst = 0
for _ in range(200):
    n = 12; Z = np.cumsum(rng.uniform(0, 1, (n, 5)), 0) * rng.uniform(.5, 1.5, 5); C = Z @ Z.T; sg = np.sqrt(C.diagonal())
    W = np.tril(rng.uniform(0, 1, (n, n)) ** 3)
    # smallest c with (WC + CW^T) <= 2 c C entrywise => growth <= c on the cone
    c = ((W @ C + C @ W.T) / (2 * C)).max(); W /= c; c1 = 1.05
    psi = np.linalg.solve(c1 * np.eye(n) - W, sg)            # = int e^{-c1 tau} e^{tau W} sigma
    assert (psi >= sg / c1 - 1e-9).all() and (W @ psi <= c1 * psi + 1e-9).all()
    worst = max(worst, np.linalg.eigvals(W).real.max())
print("cone lemma ok, largest eigenvalue / bound", worst)
Phi = lambda r: .5 * (1 + erf(r / sqrt(2)))
ks = []
for r in np.linspace(0, 8, 801):
    P = Phi(r); F = (1 + r * r) * P + r * exp(-r * r / 2) / sqrt(2 * pi); ks.append(sqrt(F) / (F + P)); assert ks[-1] <= 1 / (2 * sqrt(P)) + 1e-12
print("static K(r): K(0)-1/sqrt2 = %.1e, decreasing: %s" % (ks[0] - 1 / sqrt(2), np.all(np.diff(ks) < 0)))
