"""LeJEPA on STL-10 at 64 px (25000 unlabelled images, stl10_64.py), minimal recipe as in res_cifar.py.
ResNet-18 with a 3 x 3 first convolution, stride 1, and max-pooling. --low L trains the first L epochs on 32 px views
(2 x 2 average of the 64 px views). Evaluation: linear probe and kNN on frozen features, 5000 train and 8000 test images,
at 64 px, and at 32 px if L > 0. No labels are used in training.
"""
import argparse, json, math, pickle, time, tarfile, urllib.request
from pathlib import Path
import torch, torch.nn as nn, torch.nn.functional as F, torchvision

p = argparse.ArgumentParser()
p.add_argument("--epochs", type=int, default=20)
p.add_argument("--lam", type=float, default=0.02)
p.add_argument("--bs", type=int, default=256)
p.add_argument("--V", type=int, default=4)
p.add_argument("--proj", type=int, default=16)
p.add_argument("--beta", type=float, default=0.0)   # weight of R_t, 0 = official recipe
p.add_argument("--t", type=float, default=2.0)
p.add_argument("--target", type=float, default=0.0)  # M1: keep SIGReg at target * E_null by dual ascent on log lam, 0 = off
p.add_argument("--eta", type=float, default=1e-3)    # M1: dual step per iteration
p.add_argument("--tmax", type=float, default=3.0)    # M2: upper end of the knots
p.add_argument("--low", type=int, default=0)   # first LOW epochs on 16 px views (2 x 2 average of the 32 px views)
p.add_argument("--time", action="store_true")
p.add_argument("--seed", type=int, default=0)
p.add_argument("--data", default=str(Path(__file__).resolve().parents[2] / "data"))
p.add_argument("--out", default="results.jsonl")
p.add_argument("--subset", type=int, default=0)   # smoke tests only
args = p.parse_args()
dev = "mps" if torch.backends.mps.is_available() else "cpu"
torch.set_num_threads(1)
torch.manual_seed(args.seed)

# ---------------- data ----------------
import numpy as np
D = np.load(Path(args.data) / "stl10_64/stl.npz")
xun, xtr, xte = (torch.from_numpy(D[k]) for k in ("unl", "xtr", "xte")); ytr, yte = (torch.from_numpy(D[k]).long() for k in ("ytr", "yte"))
if args.subset:
    xun = xun[:args.subset]
xun = xun.to(dev)
xtr, xte = xtr.to(dev), xte.to(dev)
mean = torch.tensor([0.4914, 0.4822, 0.4465], device=dev).view(1, 3, 1, 1)
std = torch.tensor([0.2470, 0.2435, 0.2616], device=dev).view(1, 3, 1, 1)
norm = lambda x: (x.float() / 255 - mean) / std

def augment(x):
    """Official view distribution at 32 px: random resized crop (scale 0.08..1), flip, colour jitter
    (0.8, 0.8, 0.8, 0.2) with p 0.8, grayscale 0.2, solarize 0.2. Blur is left out at this resolution."""
    n = x.shape[0]; x = x.float() / 255
    U = lambda a, b: torch.empty(n, device=dev).uniform_(a, b)
    s = torch.sqrt(U(0.08, 1.0)); r = torch.exp(U(math.log(3 / 4), math.log(4 / 3)))
    sx, sy = (s * r.sqrt()).clamp(max=1), (s / r.sqrt()).clamp(max=1)
    tx, ty = (1 - sx) * U(-1, 1), (1 - sy) * U(-1, 1)
    flip = torch.where(torch.rand(n, device=dev) < 0.5, -1.0, 1.0)
    theta = torch.zeros(n, 2, 3, device=dev)
    theta[:, 0, 0], theta[:, 0, 2], theta[:, 1, 1], theta[:, 1, 2] = sx * flip, tx, sy, ty
    x = F.grid_sample(x, F.affine_grid(theta, x.shape, align_corners=False), align_corners=False, padding_mode="reflection")
    jit = (torch.rand(n, device=dev) < 0.8).view(n, 1, 1, 1)
    one = lambda v: torch.where(jit, v.view(n, 1, 1, 1), torch.ones_like(v).view(n, 1, 1, 1))
    y = x * one(U(0.2, 1.8))
    m = y.mean(dim=(1, 2, 3), keepdim=True); y = (y - m) * one(U(0.2, 1.8)) + m
    g = (0.299 * y[:, :1] + 0.587 * y[:, 1:2] + 0.114 * y[:, 2:]).expand_as(y)
    y = (y - g) * one(U(0.2, 1.8)) + g
    # hue: rotate the chroma plane of YIQ by up to 0.2 of a turn
    ang = torch.where(jit.view(n), U(-0.2, 0.2) * 2 * math.pi, torch.zeros(n, device=dev))
    Y = 0.299 * y[:, 0] + 0.587 * y[:, 1] + 0.114 * y[:, 2]
    I = 0.596 * y[:, 0] - 0.274 * y[:, 1] - 0.322 * y[:, 2]
    Q = 0.211 * y[:, 0] - 0.523 * y[:, 1] + 0.312 * y[:, 2]
    c, sn = ang.cos().view(n, 1, 1), ang.sin().view(n, 1, 1)
    I, Q = c * I - sn * Q, sn * I + c * Q
    y = torch.stack([Y + 0.956 * I + 0.621 * Q, Y - 0.272 * I - 0.647 * Q, Y - 1.106 * I + 1.703 * Q], 1).clamp(0, 1)
    gray = (torch.rand(n, device=dev) < 0.2).view(n, 1, 1, 1)
    y = torch.where(gray, (0.299 * y[:, :1] + 0.587 * y[:, 1:2] + 0.114 * y[:, 2:]).expand_as(y), y)
    sol = (torch.rand(n, device=dev) < 0.2).view(n, 1, 1, 1)
    y = torch.where(sol & (y >= 0.5), 1 - y, y)
    return (y - mean) / std

# ---------------- model ----------------
net = torchvision.models.resnet18(num_classes=10)
net.conv1 = nn.Conv2d(3, 64, 3, 1, 1, bias=False); net.fc = nn.Identity()
proj = torchvision.ops.MLP(512, [2048, 2048, args.proj], norm_layer=nn.BatchNorm1d)
net, proj = net.to(dev), proj.to(dev)

# ---------------- SIGReg, official form ----------------
KN = torch.linspace(0, args.tmax, 17, device=dev); DT = args.tmax / 16
W = torch.full((17,), 2 * DT, device=dev); W[[0, -1]] = DT
PHI = torch.exp(-KN.square() / 2); W = W * PHI
def sigreg(z):
    """z: (V, N, K). Mean over views and 256 random unit slices of N * Epps-Pulley."""
    A = torch.randn(z.shape[-1], 256, device=dev); A = A / A.norm(dim=0)
    xt = (z @ A).unsqueeze(-1) * KN
    err = (xt.cos().mean(-3) - PHI).square() + xt.sin().mean(-3).square()
    return ((err @ W) * z.shape[-2]).mean()

# expected statistic under N(0, I): E N |phi_N(t) - e^{-t^2/2}|^2 = 1 - e^{-t^2} for every N and every slice
E_NULL = (W * (1 - torch.exp(-KN.square()))).sum().item()

def R_t(z, t):
    """log of the mean over distinct pairs of exp(-2t(1 - cos)); z: (N, K)."""
    u = F.normalize(z, dim=-1); n = u.shape[0]
    e = (-2 * t * (1 - u @ u.T)).masked_fill(torch.eye(n, dtype=torch.bool, device=z.device), -float("inf"))
    return torch.logsumexp(e.flatten(), 0) - math.log(n * (n - 1))

def R_t_uniform(t, K):
    """Exact R_t of the uniform law on S^{K-1}: -2t + log 0F1(; K/2; t^2)."""
    s, term, n = 1.0, 1.0, 0
    while term > 1e-16:
        term *= t * t / ((n + 1) * (K / 2 + n)); s += term; n += 1
    return -2 * t + math.log(s)

opt = torch.optim.AdamW([{"params": list(net.parameters()) + list(proj.parameters()), "lr": 2e-3, "weight_decay": 5e-4}])
spe = len(xun) // args.bs; total = spe * args.epochs
sched = torch.optim.lr_scheduler.SequentialLR(opt, [torch.optim.lr_scheduler.LinearLR(opt, 0.01, total_iters=spe),
    torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=total - spe, eta_min=1e-3)], milestones=[spe])

def eff_rank(f):
    f = f - f.mean(0); s = torch.linalg.svdvals(f.float().cpu()) ** 2
    q = s / s.sum(); q = q[q > 0]
    return math.exp(-(q * q.log()).sum().item())

@torch.no_grad()
def feats(X, px=64):
    return torch.cat([net(norm(X[i:i + 500]) if px == 64 else F.avg_pool2d(norm(X[i:i + 500]), 2)) for i in range(0, len(X), 500)])

@torch.enable_grad()
def linear_probe(ftr, fte, seed):
    """Logistic regression on standardized frozen features: Adam, 100 epochs, batch 256, lr 1e-3, wd 1e-6."""
    mu, sd = ftr.mean(0), ftr.std(0) + 1e-6
    a, b = (ftr - mu) / sd, (fte - mu) / sd
    g = torch.Generator(device="cpu").manual_seed(seed)
    clf = nn.Linear(512, 10).to(dev); o = torch.optim.Adam(clf.parameters(), lr=1e-3, weight_decay=1e-6)
    y = ytr.to(dev)
    for _ in range(100):
        perm = torch.randperm(len(a), generator=g).to(dev)
        for i in range(0, len(a), 256):
            j = perm[i:i + 256]; o.zero_grad(); F.cross_entropy(clf(a[j]), y[j]).backward(); o.step()
    with torch.no_grad():
        return (clf(b).argmax(1).cpu() == yte).float().mean().item()

@torch.no_grad()
def evaluate(px):
    net.eval(); ftr, fte = feats(xtr, px), feats(xte, px)
    a, b = F.normalize(ftr, dim=1), F.normalize(fte, dim=1); w, idx = (b @ a.T).topk(20, dim=1)
    votes = torch.zeros(len(b), 10, device=dev).scatter_add_(1, ytr.to(dev)[idx], (w / 0.07).exp())
    knn = (votes.argmax(1).cpu() == yte).float().mean().item(); lin = linear_probe(ftr, fte, args.seed); net.train()
    return {f"linear{px}": lin, f"knn{px}": knn, f"erank{px}": eff_rank(ftr)}

if args.time:
    for px in (32, 64):
        for it in range(40):
            if it == 10: torch.mps.synchronize(); t0 = time.time()
            xb = xun[torch.randint(len(xun), (args.bs,), device=dev)]; vw = torch.cat([augment(xb) for _ in range(args.V)]); emb = net(F.avg_pool2d(vw, 2) if px == 32 else vw); z = proj(emb).view(args.V, args.bs, -1)
            loss = (1 - args.lam) * (z.mean(0) - z).square().mean() + args.lam * sigreg(z); opt.zero_grad(set_to_none=True); loss.backward(); opt.step()
        torch.mps.synchronize(); print(px, "px: %.3f s per step, %.2f min per epoch" % ((time.time() - t0) / 30, (time.time() - t0) / 30 * spe / 60), flush=True)
    raise SystemExit
t0 = time.time(); lam = args.lam; log = {"lam": [], "ratio": []}
for ep in range(args.epochs):
    lam_sum, ratio_sum = 0.0, 0.0
    perm = torch.randperm(len(xun), device=dev)
    for it in range(spe):
        xb = xun[perm[it * args.bs:(it + 1) * args.bs]]
        vw = torch.cat([augment(xb) for _ in range(args.V)]); emb = net(F.avg_pool2d(vw, 2) if ep < args.low else vw)
        z = proj(emb).view(args.V, args.bs, -1)
        inv = (z.mean(0) - z).square().mean()
        reg = sigreg(z)
        loss = (1 - lam) * inv + lam * reg
        ratio = reg.item() / E_NULL; lam_sum += lam; ratio_sum += ratio
        if args.target > 0:
            lam = min(max(lam * math.exp(args.eta * (ratio - args.target)), 1e-4), 0.5)
        if args.beta > 0:
            loss = loss + args.beta * sum(R_t(z[v], args.t) for v in range(args.V)) / args.V
        opt.zero_grad(set_to_none=True); loss.backward(); opt.step(); sched.step()
    log["lam"].append(lam_sum / spe); log["ratio"].append(ratio_sum / spe)
    print(f"epoch {ep + 1}/{args.epochs} lam {log['lam'][-1]:.4f} S/E0 {log['ratio'][-1]:.2f} loss {loss.item():.4f} inv {inv.item():.4f} reg {reg.item():.4f} "
          f"{(time.time() - t0) / 60:.1f} min", flush=True)
train_min = (time.time() - t0) / 60
res = evaluate(64) | (evaluate(32) if args.low else {}) | vars(args) | {"train_minutes": train_min, "log": log}
print(json.dumps({k: v for k, v in res.items() if k != "spec"}))
with open(args.out, "a") as f:
    f.write(json.dumps(res) + "\n")
