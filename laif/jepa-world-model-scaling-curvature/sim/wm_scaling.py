"""Compute frontier of the H-step rollout l1 error of a low-rank linear predictor trained by SGD
in a linear-Gaussian controlled latent world. The rollout error is computed exactly (Gaussian)."""
import numpy as np, sys
D, U, H, BATCH = 48, 4, 9, 32
rng0 = np.random.default_rng(0)
Q, _ = np.linalg.qr(rng0.standard_normal((D, D)))
rho = np.linspace(0.97, 0.3, D)
A = Q @ np.diag(rho) @ Q.T
Bm = rng0.standard_normal((D, U)) * 0.3
qn = np.arange(1, D + 1) ** -1.2                     # driving-noise spectrum
Sw = Q @ np.diag(qn) @ Q.T
# stationary state covariance under Gaussian actions u ~ N(0, I)
Sz = np.zeros((D, D))
for _ in range(2000): Sz = A @ Sz @ A.T + Bm @ Bm.T + Sw
Lz, Lw = np.linalg.cholesky(Sz), np.linalg.cholesky(Sw)

def rollout_l1(W, V):
    """per step s=1..H: mean over coordinates of E|z_s - zhat_s| (both Gaussian, exact)."""
    tot, Ap, Wp = [], np.eye(D), np.eye(D)
    for s in range(1, H + 1):
        # propagate: e_s = (A^s - W^s) z0 + sum_r (A^{s-1-r} B - W^{s-1-r} V) u_r + sum_r A^{s-1-r} w_r
        Ap, Wp = A @ Ap, W @ Wp
        var = np.einsum('ij,ij->i', (Ap - Wp) @ Lz, (Ap - Wp) @ Lz)
        P, Ph, Pw = np.eye(D), np.eye(D), np.eye(D)
        for r in range(s):                           # power s-1-r
            G = P @ Bm - Ph @ V
            var += np.einsum('ij,ij->i', G, G) + np.einsum('ij,ij->i', Pw @ Lw, Pw @ Lw)
            P, Ph, Pw = A @ P, W @ Ph, A @ Pw
        tot.append(np.sqrt(2 / np.pi) * np.sqrt(var).mean())
    return np.array(tot)

def train(K, steps, lr, seed, evals, tail=0.1):
    rng = np.random.default_rng(seed)
    P = rng.standard_normal((D, K)) * 1e-3; Qk = rng.standard_normal((K, D)) * 1e-3
    V = np.zeros((D, U)); out = {}
    Wa, Va = P @ Qk, V.copy()                       # tail average over the last ~10% of steps
    for t in range(1, steps + 1):
        z = rng.standard_normal((BATCH, D)) @ Lz.T; u = rng.standard_normal((BATCH, U))
        zn = z @ A.T + u @ Bm.T + rng.standard_normal((BATCH, D)) @ Lw.T
        r = z @ Qk.T @ P.T + u @ V.T - zn              # residual
        gW = r.T @ z / BATCH; eta = lr
        P, Qk, V = P - eta * gW @ Qk.T, Qk - eta * P.T @ gW, V - eta * r.T @ u / BATCH
        c = 1 / max(1.0, tail * t); Wa += c * (P @ Qk - Wa); Va += c * (V - Va)
        if t in evals: out[t] = rollout_l1(Wa, Va)
    return out

if __name__ == '__main__':
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    evals = set(np.unique(np.round(np.logspace(1, np.log10(steps), 30)).astype(int)))
    E_inf = rollout_l1(A, Bm)
    rows = []
    for K in [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48]:
        res = [train(K, steps, 0.02, s, evals) for s in range(2)]
        for t in sorted(evals):
            C = 6 * (2 * D * K + D * U) * BATCH * t
            rows.append((K, t, C, *np.mean([r[t] for r in res], axis=0)))
        print(K, rows[-1][:4], flush=True)
    np.save('wm_rows.npy', np.array(rows)); print('E_inf', E_inf.mean())
