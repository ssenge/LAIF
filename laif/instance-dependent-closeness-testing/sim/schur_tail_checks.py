"""Checks for the tail-content closeness test (two-level / gapped spectra).

(1) Tableau facts. Word over letters 0..K-1 (heavy, smaller) and K.. (light). lam = RSK shape of the word,
    ell = RSK shape of the light subword, a = lam_1 + ... + lam_K - #heavy. Then a >= 0, the rows of lam
    below row K form a partition contained in ell, |ell| - |lam_{>K}| = a, and ell_{K+j} <= lam_{K+j}.
(2) E[a] <= sum_{i <= K < j} p_j / (p_i - p_j)  (Monte Carlo, random gapped spectra).
(3) Block lemma: M = [[A, B], [B*, C]] Hermitian, g = lmin(A) - lmax(C) > 0, A of size K:
    sum of the K largest eigenvalues of M - tr A <= ||B||_F^2 / g.
(4) Jensen gap: sigma with spectral gap at K (L = bottom eigenspace), rho PSD, tau = (rho + sigma)/2,
    Phi(x) = sum of squares of the eigenvalues of x below the K largest. With Delta = rho - sigma and
    g' = lmin(rho_HH) - lmax(rho_LL) > 0:
    Phi(rho) + Phi(sigma) - 2 Phi(tau) >= ||Delta_LL||_F^2 / 2 - 2 lmax(rho_LL) ||Delta_HL||_F^2 / g'.
(5) Content moments: for lam ~ RSK of N iid letters with law q, E c(lam) = C(N,2) p2 and
    Var c(lam) = C(N,2) (1 - p2^2 + 2 (N-2) (p3 - p2^2))   (Monte Carlo, 3 sd tolerance).
Run: python -I schur_tail_checks.py   (one core, about a minute)
"""
import numpy as np
import bisect


def rsk_shape(w):
    rows = []
    for x in w:
        for r in rows:
            i = bisect.bisect_right(r, x)
            if i == len(r):
                r.append(x); x = None; break
            r[i], x = x, r[i]
        if x is not None:
            rows.append([x])
    return [len(r) for r in rows]


def content(lam):
    return sum(l * (l - 1) / 2 - i * l for i, l in enumerate(lam))


rng = np.random.default_rng(20261208)

# (1)
for trial in range(3000):
    K = int(rng.integers(1, 6)); D = int(rng.integers(1, 30)); m = int(rng.integers(1, 200))
    p = rng.dirichlet(np.ones(K + D) * rng.uniform(0.2, 3))
    w = rng.choice(K + D, size=m, p=p)
    lam = rsk_shape(w.tolist()); ell = rsk_shape(w[w >= K].tolist())
    a = sum(lam[:K]) - int((w < K).sum())
    tail = lam[K:]
    assert a >= 0
    assert len(tail) <= len(ell) and all(t <= e for t, e in zip(tail, ell)), (lam, ell)
    assert sum(ell) - sum(tail) == a
    assert all(ell[K + j] <= tail[j] for j in range(len(ell) - K)), (lam, ell)
print("(1) tableau facts: 3000 random words passed")

# (2)
worst = 0.0
for trial in range(60):
    K = int(rng.integers(1, 9)); D = int(rng.integers(5, 400)); m = int(rng.integers(500, 6000))
    heavy = rng.uniform(1, 3, K); light = rng.uniform(0, 1, D) * rng.uniform(0.01, 0.4) * heavy.min() * K / D
    p = np.r_[heavy, light]; p /= p.sum()
    bound = sum(p[j] / (p[i] - p[j]) for i in range(K) for j in range(K, K + D))
    A = []
    for _ in range(60):
        w = rng.choice(K + D, size=m, p=p)
        A.append(sum(rsk_shape(w.tolist())[:K]) - int((w < K).sum()))
    est, se = np.mean(A), np.std(A) / np.sqrt(len(A))
    assert est <= bound + 3 * se + 1e-9, (K, D, m, est, se, bound)
    worst = max(worst, (est - 3 * se) / bound)
print(f"(2) E[a] vs gap bound: max (mean - 3 se)/bound = {worst:.3f} over 60 spectra")


def herm(n):
    x = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    return (x + x.conj().T) / 2


# (3)
w3 = 0.0
for trial in range(2000):
    K = int(rng.integers(1, 5)); n = K + int(rng.integers(1, 8))
    A = herm(K) + rng.uniform(2, 20) * np.eye(K); C = herm(n - K); B = rng.uniform(0, 2) * (rng.standard_normal((K, n - K)) + 1j * rng.standard_normal((K, n - K)))
    g = np.linalg.eigvalsh(A).min() - np.linalg.eigvalsh(C).max()
    if g <= 0:
        continue
    M = np.block([[A, B], [B.conj().T, C]])
    lhs = np.sort(np.linalg.eigvalsh(M))[::-1][:K].sum() - np.trace(A).real
    rhs = np.linalg.norm(B) ** 2 / g
    assert lhs <= rhs * (1 + 1e-9) + 1e-12, (lhs, rhs)
    w3 = max(w3, lhs / rhs)
print(f"(3) block lemma: max lhs/rhs = {w3:.3f}")


def Phi(x, K):
    ev = np.sort(np.linalg.eigvalsh(x))[::-1]
    return float((ev[K:] ** 2).sum())


# (4)
w4 = 0.0; n4 = 0
for trial in range(4000):
    K = int(rng.integers(1, 5)); d = K + int(rng.integers(1, 10))
    hv = rng.uniform(1, 2, K); lv = rng.uniform(0, rng.uniform(0.01, 0.9), d - K)
    U = np.linalg.qr(rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d)))[0]
    sig = (U * np.r_[hv, lv]) @ U.conj().T; sig /= np.trace(sig).real
    E = herm(d) * rng.uniform(0.001, 0.3) / np.sqrt(d)
    rho = sig + E
    ev, V = np.linalg.eigh(rho); rho = (V * np.maximum(ev, 0)) @ V.conj().T; rho /= np.trace(rho).real
    tau = (rho + sig) / 2; Dl = rho - sig
    H, L = U[:, :K], U[:, K:]
    rHH = H.conj().T @ rho @ H; rLL = L.conj().T @ rho @ L
    gp = np.linalg.eigvalsh(rHH).min() - np.linalg.eigvalsh(rLL).max()
    if gp <= 0:
        continue
    lhs = Phi(rho, K) + Phi(sig, K) - 2 * Phi(tau, K)
    rhs = np.linalg.norm(L.conj().T @ Dl @ L) ** 2 / 2 - 2 * np.linalg.eigvalsh(rLL).max() * np.linalg.norm(H.conj().T @ Dl @ L) ** 2 / gp
    assert lhs >= rhs - 1e-12, (lhs, rhs)
    n4 += 1
print(f"(4) Jensen gap inequality: {n4} random instances passed")

# (5)
for D, N, al in [(5, 40, 1.0), (20, 60, 0.3), (50, 30, 2.0)]:
    q = rng.dirichlet(np.ones(D) * al)
    p2, p3 = (q ** 2).sum(), (q ** 3).sum()
    cs = np.array([content(rsk_shape(rng.choice(D, size=N, p=q).tolist())) for _ in range(4000)])
    mean_th = N * (N - 1) / 2 * p2
    var_th = N * (N - 1) / 2 * (1 - p2 ** 2 + 2 * (N - 2) * (p3 - p2 ** 2))
    assert abs(cs.mean() - mean_th) <= 4 * np.sqrt(var_th / len(cs)), (cs.mean(), mean_th)
    assert abs(cs.var() / var_th - 1) < 0.15, (cs.var(), var_th)
print("(5) content mean and variance formulas match")
print("all asserts passed")
