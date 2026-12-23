"""Invariance costs of linear features of CIFAR-10 pixels under the view distribution, at 32 px and at 16 px (2 x 2 average).
Directions fitted on 40000 images, costs evaluated on views of the other 10000. CPU, one core."""
import math, re, sys, time
from pathlib import Path
import torch, torch.nn.functional as F
from scipy.linalg import eigh
torch.set_num_threads(1); torch.manual_seed(0); dev = "cpu"
src = open(Path(__file__).with_name("res_cifar.py")).read()
class args: data = sys.argv[1]; subset = 0
import pickle, tarfile, urllib.request
a = src.index("def load_cifar"); b = src.index("# ---------------- model"); exec(src[a:b])
xtr = xtr[torch.randperm(50000)]
def moments(X, reps):
    d = 3072; S = torch.zeros(d, d, dtype=torch.float64); C = S.clone(); m = torch.zeros(d, dtype=torch.float64); n = 0
    for _ in range(reps):
        for i in range(0, len(X), 1000):
            u, v = (augment(X[i:i + 1000]).flatten(1) for _ in range(2)); c = u.T @ v
            S += (u.T @ u + v.T @ v).double() / 2; C += (c + c.T).double() / 2; m += (u.sum(0) + v.sum(0)).double() / 2; n += len(u)
    m /= n; return S / n - torch.outer(m, m), C / n - torch.outer(m, m)
t0 = time.time(); St, Ct = moments(xtr[:40000], 4); Se, Ce = moments(xtr[40000:], 4); print("moments %.0f s" % (time.time() - t0), flush=True)
P = torch.zeros(768, 3072, dtype=torch.float64)          # 2 x 2 average
for c in range(3):
    for y in range(32):
        for x in range(32): P[c * 256 + (y // 2) * 16 + x // 2, c * 1024 + y * 32 + x] = 0.25
z = torch.randn(4, 3, 32, 32, dtype=torch.float64); assert torch.allclose(z.flatten(1) @ P.T, F.avg_pool2d(z, 2).flatten(1))
def costs(S, C, S2, C2, rel, K=64):
    r = rel * S.trace().item() / len(S); w, U = eigh(C.numpy(), (S + r * torch.eye(len(S))).numpy(), subset_by_index=[len(S) - K, len(S) - 1]); U = torch.from_numpy(U[:, ::-1].copy())
    # held-out costs of the K-dimensional spans: eigenvalues of the compressed problem
    out = {}
    for k in (4, 8, 16, 32, 64):
        V = U[:, :k]; out[k] = (2 * (1 - torch.from_numpy(eigh((V.T @ C2 @ V).numpy(), (V.T @ S2 @ V).numpy(), eigvals_only=True)))).sort().values
    return out
for rel in (1e-4, 1e-3, 1e-2, 1e-1):          # ridge relative to the mean variance
    full = costs(St, Ct, Se, Ce, rel); low = costs(P @ St @ P.T, P @ Ct @ P.T, P @ Se @ P.T, P @ Ce @ P.T, rel)
    print("ridge", rel, {k: "%.3f / %.3f = %.4f" % (low[k].sum(), full[k].sum(), low[k].sum() / full[k].sum()) for k in full})
    print("  32 px", [round(v, 2) for v in full[16].tolist()]); print("  16 px", [round(v, 2) for v in low[16].tolist()], flush=True)
