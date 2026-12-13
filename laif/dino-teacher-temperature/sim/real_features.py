"""Free linear DINO head on frozen CIFAR-10 features: is the uniform state left exactly when tau_t < tau_s rho_1?

Features: a randomly initialized ResNet-18 (CIFAR stem), two DINO-style augmented views per image (V views per image,
all pairs used). rho_1: top canonical correlation of the two views (symmetrized cross-covariance, centred features).
Head: K prototypes, logits W z, student softmax(W z/tau_s), teacher softmax((W z' - c)/tau_t) with c the batch mean
of the teacher logits (centering), stop-gradient, instantaneous teacher, cross-entropy, small init W ~ 1e-4.
"""
import os, sys, math, pickle, numpy as np, torch, torch.nn as nn, torch.nn.functional as F
from pathlib import Path
import torchvision

torch.set_num_threads(1)
torch.manual_seed(0)
DATA = Path(os.environ.get("CIFAR_DIR", Path(__file__).resolve().parents[2] / "data")) / "cifar-10-batches-py"  # python version of CIFAR-10

def load(n):
    with open(DATA / "data_batch_1", "rb") as f:
        d = pickle.load(f, encoding="bytes")
    return torch.tensor(d[b"data"][:n]).view(n, 3, 32, 32)

def augment(x, g):
    """Random resized crop (scale 0.2..1), flip, colour jitter 0.4 (p 0.8), grayscale 0.2."""
    n = x.shape[0]; x = x.float() / 255
    U = lambda a, b: torch.empty(n).uniform_(a, b, generator=g)
    s = torch.sqrt(U(0.2, 1.0)); r = torch.exp(U(math.log(3 / 4), math.log(4 / 3)))
    sx, sy = (s * r.sqrt()).clamp(max=1), (s / r.sqrt()).clamp(max=1)
    tx, ty = (1 - sx) * U(-1, 1), (1 - sy) * U(-1, 1)
    flip = torch.where(torch.rand(n, generator=g) < 0.5, -1.0, 1.0)
    th = torch.zeros(n, 2, 3); th[:, 0, 0], th[:, 0, 2], th[:, 1, 1], th[:, 1, 2] = sx * flip, tx, sy, ty
    x = F.grid_sample(x, F.affine_grid(th, x.shape, align_corners=False), align_corners=False, padding_mode="reflection")
    jit = (torch.rand(n, generator=g) < 0.8).view(n, 1, 1, 1)
    b, c, sa = [torch.where(jit, U(0.6, 1.4).view(n, 1, 1, 1), torch.ones(n, 1, 1, 1)) for _ in range(3)]
    x = x * b; m = x.mean(dim=(1, 2, 3), keepdim=True); x = (x - m) * c + m
    gr = (0.299 * x[:, :1] + 0.587 * x[:, 1:2] + 0.114 * x[:, 2:]).expand_as(x); x = (x - gr) * sa + gr
    gray = (torch.rand(n, generator=g) < 0.2).view(n, 1, 1, 1)
    return torch.where(gray, (0.299 * x[:, :1] + 0.587 * x[:, 1:2] + 0.114 * x[:, 2:]).expand_as(x), x)

def backbone():
    m = torchvision.models.resnet18(num_classes=10)
    m.conv1 = nn.Conv2d(3, 64, 3, 1, 1, bias=False); m.maxpool = nn.Identity(); m.fc = nn.Identity()
    return m.eval()

@torch.no_grad()
def features(n, V, seed):
    g = torch.Generator().manual_seed(seed); net = backbone(); x = load(n)
    out = []
    for v in range(V):
        out.append(torch.cat([net(augment(x[i:i + 250], g)) for i in range(0, n, 250)]))
    return torch.stack(out)                                  # V x n x d

def whiten_pairs(Fv):
    V, n, d = Fv.shape
    mu = Fv.reshape(-1, d).mean(0); X = Fv - mu
    S = torch.einsum("vnd,vne->de", X, X) / (V * n)
    ev, Q = torch.linalg.eigh(S); keep = ev > 1e-6 * ev.max()
    Wh = Q[:, keep] / ev[keep].sqrt()                       # whitening on the support
    Z = X @ Wh
    C = sum(Z[a].T @ Z[b] + Z[b].T @ Z[a] for a in range(V) for b in range(V) if a < b) / (V * (V - 1) * n)
    rho = torch.linalg.eigvalsh(C).flip(0)
    return Z, rho

def train_head(Z, K, ts, tt, steps, seed, bs=512):
    V, n, d = Z.shape
    g = torch.Generator().manual_seed(seed)
    lr = 0.2 * K * ts ** 2                                   # stable step: lr times the largest linear rate < 1
    W = (1e-4 * torch.randn(K, d, generator=g)).requires_grad_()
    w0 = (W - W.mean(0)).norm().item()
    opt = torch.optim.SGD([W], lr=lr)
    for t in range(steps):
        i = torch.randint(0, n, (bs,), generator=g); a = torch.randint(0, V, (bs,), generator=g)
        b = (a + torch.randint(1, V, (bs,), generator=g)) % V
        zs, zt = Z[a, i], Z[b, i]
        with torch.no_grad():
            lt = zt @ W.T; pt = F.softmax((lt - lt.mean(0)) / tt, dim=1)
        loss = -(pt * F.log_softmax(zs @ W.T / ts, dim=1)).sum(1).mean()
        opt.zero_grad(); loss.backward(); opt.step()
    with torch.no_grad():
        return (W - W.mean(0)).norm().item() / w0

if __name__ == "__main__":
    n, V = int(sys.argv[1]) if len(sys.argv) > 1 else 4000, 4
    Fv = features(n, V, 0)
    Z, rho = whiten_pairs(Fv)
    ts = 0.1
    print("top canonical correlations:", np.round(rho[:5].numpy(), 3), " predicted tau_t* = %.4f" % (ts * rho[0]))
    for K in (2, 16):
        for f in (0.5, 0.8, 0.9, 0.97, 1.03, 1.1, 1.3):
            tt = f * ts * rho[0].item()
            norms = [train_head(Z, K, ts, tt, 6000, s) for s in range(2)]
            print("K = %2d  tau_t = %.4f (%.2f x tau_t*): spread of W final/initial = %.2e, %.2e" % (K, tt, f, *norms))
            assert (min(norms) > 5) if f < 1 else (max(norms) < 1e-3), (K, f, norms)
    print("ok: the uniform state is left below tau_s rho_1 and attracting above it (factors 0.97 and 1.03)")
