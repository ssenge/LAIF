"""Maximum-likelihood encoder of the two-view spiked model with isotropic noise, by EM on the sample covariance (sketch).
Stacked x = L z + sigma e, z = (s, n_1, n_2), L = [[A, B1, 0], [A, 0, B2]]. The encoder is the posterior mean of s given x_1,
with row space A^T Sigma_11^{-1}. Compared with CCA (whitened latent prediction), the best ridge of Theorem 8 and PLS."""
import numpy as np
rng = np.random.default_rng(3)
top = lambda M, k: (lambda w, V: V[:, np.argsort(w)[::-1][:k]])(*np.linalg.eigh((M + M.T) / 2))
isq = lambda M: (lambda w, V: V @ np.diag(w**-0.5) @ V.T)(*np.linalg.eigh(M))


def em(S, d, r, q, A, B1, B2, s2, iters=3000, tol=1e-12):
    k = r + 2 * q; P1 = np.diag(np.r_[np.ones(r + q), np.zeros(q)]); P2 = np.diag(np.r_[np.ones(r), np.zeros(q), np.ones(q)])
    for _ in range(iters):
        L = np.block([[A, B1, np.zeros((d, q))], [A, np.zeros((d, q)), B2]])
        beta = np.linalg.solve(L @ L.T + s2 * np.eye(2 * d), L).T
        Ezz = np.eye(k) - beta @ L + beta @ S @ beta.T; Ezx = beta @ S
        Th = np.linalg.solve(P1 @ Ezz @ P1 + P2 @ Ezz @ P2, P1 @ Ezx[:, :d] + P2 @ Ezx[:, d:]).T   # d x k
        An, B1n, B2n = Th[:, :r], Th[:, r:r + q], Th[:, r + q:]
        Ln = np.block([[An, B1n, np.zeros((d, q))], [An, np.zeros((d, q)), B2n]])
        s2n = np.trace(S - 2 * Ln @ Ezx + Ln @ Ezz @ Ln.T) / (2 * d)
        done = np.max(np.abs(An @ An.T - A @ A.T)) < tol; A, B1, B2, s2 = An, B1n, B2n, s2n
        if done: break
    return A, B1, B2, s2


def trial(d, r, q, a, s2, nu, n, reps, lam):
    Q, _ = np.linalg.qr(rng.standard_normal((d, r + 2 * q))); U = Q[:, :r]; A = U * a; B1 = Q[:, r:r + q]; B2 = Q[:, r + q:]
    S11 = A @ A.T + nu * B1 @ B1.T + s2 * np.eye(d)
    risk = lambda E: r - np.trace(np.linalg.solve(E @ S11 @ E.T, E @ A) @ (E @ A).T)
    r0 = r - np.sum(a**2 / (a**2 + s2)); out = {k: [] for k in ['cca', 'ridge', 'pls', 'mle']}
    for _ in range(reps):
        s = rng.standard_normal((n, r)); sig = np.sqrt(s2)
        x1 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B1.T + sig * rng.standard_normal((n, d))
        x2 = s @ A.T + np.sqrt(nu) * rng.standard_normal((n, q)) @ B2.T + sig * rng.standard_normal((n, d))
        X = np.c_[x1, x2]; S = X.T @ X / n; T11, T22, T21 = S[:d, :d], S[d:, d:], S[d:, :d]
        for name, l in [('cca', 0.0), ('ridge', lam)]:
            W1, W2 = isq(T11 + l * np.eye(d)), isq(T22 + l * np.eye(d)); K = W2 @ T21 @ W1
            out[name].append(risk((W1 @ top(K.T @ K, r)).T) - r0)
        P = top((T21 + T21.T) / 2, r); out['pls'].append(risk(P.T) - r0)
        # init: PLS directions for A, residual top directions of each view for B_v, s2 from the trailing spectrum
        Ai = P * np.sqrt(np.maximum(np.diag(P.T @ T21 @ P), 1e-3))
        R1 = T11 - Ai @ Ai.T; R2 = T22 - Ai @ Ai.T; s2i = np.mean(np.sort(np.linalg.eigvalsh(R1))[:d - r - q])
        B1i = top(R1, q) * np.sqrt(max(np.max(np.linalg.eigvalsh(R1)) - s2i, 1e-3)); B2i = top(R2, q) * np.sqrt(max(np.max(np.linalg.eigvalsh(R2)) - s2i, 1e-3))
        Ah, B1h, _, s2h = em(S, d, r, q, Ai, B1i, B2i, s2i)
        out['mle'].append(risk(np.linalg.solve(Ah @ Ah.T + B1h @ B1h.T + s2h * np.eye(d), Ah).T) - r0)
    return {k: (n * np.mean(v), n * np.std(v) / np.sqrt(reps)) for k, v in out.items()}


if __name__ == "__main__":
    import sys
    n, reps = int(sys.argv[1]), int(sys.argv[2])
    # (d, r, q, a, nu, best ridge lambda of Theorem 8, n * bound of Theorem 10 in the model with B_v free, from fisher_structured.run)
    for d, r, q, a, nu, lam, bnd in [(6, 1, 1, [1.0], 0.5, 3.17, 0.4275), (6, 1, 1, [1.0], 100.0, 0.305, 0.4008),
                                     (8, 2, 2, [1.0, 0.7], 0.5, 0.96, 2.0829), (8, 2, 2, [1.0, 0.7], 100.0, 0.15, 1.8863)]:
        res = trial(d, r, q, np.array(a), 0.25, nu, n, reps, lam); (m, e), cca, rid = res['mle'], res['cca'][0], res['ridge'][0]
        print(f"d {d} r {r} q {q} nu {nu}: bound {bnd}   " + "   ".join(f"{k} {mm:.3f}+-{ee:.3f}" for k, (mm, ee) in res.items()), flush=True)
        assert abs(m - bnd) < 3 * e + 0.1 * bnd and m < rid and m < cca / 3
    print("all asserts passed")
