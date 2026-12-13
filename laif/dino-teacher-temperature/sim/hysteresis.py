"""Hysteresis of the DINO head at teacher temperatures above the linear threshold tau_s rho_1.

Gaussian two-view features, R = diag(rho), online SGD on the DINO cross-entropy (stop-gradient, centred teacher,
instantaneous teacher). Cold start: W ~ 1e-4 at the target tau_t. Warm start: 3000 steps at tau_t = 0.5 tau_s rho_1,
then the target tau_t. Reports the final spread |PW| (0 = uniform output).
"""
import sys, torch, torch.nn.functional as F
torch.set_num_threads(1)

def run(K, rho, ts, tt_target, warm, steps, seed, bs=4096):
    g = torch.Generator().manual_seed(seed); d = len(rho); r = torch.tensor(rho)
    W = 1e-4 * torch.randn(K, d, generator=g); lr = 0.2 * K * ts ** 2
    sched = ([0.5 * ts * rho[0]] * 3000 if warm else []) + [tt_target] * steps
    for tt in sched:
        z = torch.randn(bs, d, generator=g); zp = r * z + (1 - r ** 2).sqrt() * torch.randn(bs, d, generator=g)
        lt = zp @ W.T; pt = F.softmax((lt - lt.mean(0)) / tt, 1); ps = F.softmax(z @ W.T / ts, 1)
        W = W + lr * (pt - ps).T @ z / (bs * ts)
    return (W - W.mean(0)).norm().item()

if __name__ == "__main__":
    rho, ts = [0.8, 0.5, 0.3, 0.1], 0.1
    for K in [int(k) for k in sys.argv[1:]] or [16, 256]:
        for f in (1.02, 1.05, 1.1, 1.2, 1.3):
            tt = f * ts * rho[0]
            c = run(K, rho, ts, tt, False, 6000, 0); w = run(K, rho, ts, tt, True, 6000, 0)
            print("K = %4d  tau_t = %.2f x tau_s rho_1: spread cold %.2e  warm %.2e" % (K, f, c, w), flush=True)
            assert c < 1e-6  # cold start collapses above the linear threshold
            if f <= 1.05: assert w > 0.1, "warm start should survive just above the threshold (K >= 16)"
            if K >= 256 and f <= 1.1: assert w > 0.1
