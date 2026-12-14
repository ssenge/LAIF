"""Hysteresis of the DINO head with an EMA teacher, Gaussian two-view features, R = diag(rho).

Same setting as hysteresis.py, but the teacher logits use Wbar, updated as Wbar <- m Wbar + (1 - m) W after each
step. Cold start: W = Wbar ~ 1e-4 at the target tau_t. Warm start: `warm` steps at tau_t = 0.5 tau_s rho_1, then the
target. Also checks the inertia count of damped systems y'' + C y' + K y = 0 (C > 0) on random instances.
"""
import os, sys, numpy as np, torch, torch.nn.functional as F
torch.set_num_threads(1)

def run(K, rho, ts, tt_target, m, warm, steps, seed, bs=4096):
    g = torch.Generator().manual_seed(seed); d = len(rho); r = torch.tensor(rho)
    W = 1e-4 * torch.randn(K, d, generator=g); Wb = W.clone(); lr = 0.2 * K * ts ** 2
    s0 = (W - W.mean(0)).norm().item()
    for tt in [0.5 * ts * rho[0]] * warm + [tt_target] * steps:
        z = torch.randn(bs, d, generator=g); zp = r * z + (1 - r ** 2).sqrt() * torch.randn(bs, d, generator=g)
        lt = zp @ Wb.T; pt = F.softmax((lt - lt.mean(0)) / tt, 1); ps = F.softmax(z @ W.T / ts, 1)
        W = W + lr * (pt - ps).T @ z / (bs * ts); Wb = m * Wb + (1 - m) * W
    return (W - W.mean(0)).norm().item(), (Wb - Wb.mean(0)).norm().item(), s0

def inertia_check(trials=300, n=6, seed=1):
    rs = np.random.default_rng(seed)
    for _ in range(trials):
        B = rs.standard_normal((n, n)); C = B @ B.T + 0.01 * np.eye(n)
        S = rs.standard_normal((n, n)); Kq = (S + S.T) / 2
        J = np.block([[np.zeros((n, n)), np.eye(n)], [-Kq, -C]])
        ev = np.linalg.eigvals(J)
        assert (ev.real > 1e-9).sum() == (np.linalg.eigvalsh(Kq) < 0).sum()
    print("inertia count: right half-plane roots = negative eigenvalues of K on %d instances" % trials)

if __name__ == "__main__":
    inertia_check()
    rho, ts = [0.8, 0.5, 0.3, 0.1], 0.1
    Ks = [int(k) for k in sys.argv[1:]] or [16, 256]
    for m in [float(x) for x in os.environ.get("EMA_M", "0.99,0.998").split(",")]:
        for K in Ks:
            for f in (1.02, 1.05, 1.1, 1.2):
                tt = f * ts * rho[0]
                c = run(K, rho, ts, tt, m, 0, 14000, 0); w = run(K, rho, ts, tt, m, 6000, 8000, 0)
                print("m = %.3f K = %4d tau_t = %.2f x tau_s rho_1: spread cold %.2e (start %.2e)  warm %.2e (teacher %.2e)"
                      % (m, K, f, c[0], c[2], w[0], w[1]), flush=True)
                assert c[0] < 0.5 * c[2]  # cold start decays towards the uniform state (slowly near the boundary)
                if f <= 1.05: assert w[0] > 0.1
                if K >= 256 and f <= 1.1: assert w[0] > 0.1
    if "SLOW" in os.environ:  # slow EMA: the warm head of K = 16 at 1.2 x decays, over a longer horizon
        w8 = run(16, rho, ts, 1.2 * ts * rho[0], 0.998, 6000, 8000, 0)
        w = run(16, rho, ts, 1.2 * ts * rho[0], 0.998, 6000, 40000, 0)
        print("m = 0.998 K = 16 tau_t = 1.20 x: warm spread %.2e after 8000 steps, %.2e after 40000" % (w8[0], w[0]))
        assert w8[0] > 1e-2 and w[0] < 1e-4
    print("ok")
