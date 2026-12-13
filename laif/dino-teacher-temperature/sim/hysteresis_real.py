"""Hysteresis on frozen random ResNet-18 CIFAR-10 features (as in real_features.py): cold start at the target tau_t
versus a warm start (3000 steps at 0.5 tau_s rho_1, then the target). Free linear head, centred teacher."""
import torch, torch.nn.functional as F
from real_features import features, whiten_pairs
torch.set_num_threads(1)

def run(Z, K, ts, tt_target, tt_warm, steps, seed, bs=512):
    V, n, d = Z.shape; g = torch.Generator().manual_seed(seed)
    W = 1e-4 * torch.randn(K, d, generator=g); lr = 0.2 * K * ts ** 2
    for tt in [tt_warm] * (3000 if tt_warm else 0) + [tt_target] * steps:
        i = torch.randint(0, n, (bs,), generator=g); a = torch.randint(0, V, (bs,), generator=g)
        b = (a + torch.randint(1, V, (bs,), generator=g)) % V
        zs, zt = Z[a, i], Z[b, i]
        lt = zt @ W.T; pt = F.softmax((lt - lt.mean(0)) / tt, 1); ps = F.softmax(zs @ W.T / ts, 1)
        W = W + lr * (pt - ps).T @ zs / (bs * ts)
    return (W - W.mean(0)).norm().item()

if __name__ == "__main__":
    Z, rho = whiten_pairs(features(4000, 4, 0)); ts = 0.1; r1 = rho[0].item()
    print("in-sample rho_1 = %.3f" % r1)
    for K in (16, 256):
        for f in (1.03, 1.06, 1.1, 1.2):
            c = run(Z, K, ts, f * ts * r1, None, 6000, 0); w = run(Z, K, ts, f * ts * r1, 0.5 * ts * r1, 6000, 0)
            print("K = %4d  tau_t = %.2f x tau_s rho_1: spread cold %.2e  warm %.2e" % (K, f, c, w), flush=True)
            assert c < 1e-6 and (f > 1.06 or w > 0.1)
