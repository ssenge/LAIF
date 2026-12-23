"""LeJEPA on CIFAR-10 with the official minimal recipe (repository rbalestr-lab/lejepa, MINIMAL.md), changed only in
model and data: ResNet-18 with a CIFAR stem instead of ViT-S/8 on Imagenette, 32 px views, no blur.
Loss (1-lam) inv + lam SIGReg, SIGReg with 256 random slices, 17 knots on t in [0, 3], trapezoid weights times
exp(-t^2/2), times N; V = 4 views; projector 512-2048-2048-K with BatchNorm; AdamW lr 2e-3 (probe 1e-3),
weight decay 5e-4 (the value stated for ResNets), one warmup epoch then cosine to 1e-3; online probe on the
detached backbone. --low L trains the first L epochs
on 16 px views, the 2 x 2 average of the 32 px views. Optional uniformity term beta * R_t (not used on the page).

Reports: offline linear probe (frozen 512-d features, no augmentation), online probe, kNN, and cluster diagnostics
on the test projections: R_t excess over the uniform law on the sphere and SIGReg against its Gaussian null.

Usage: python res_cifar.py --seed 0 --epochs 20 --low 14 --out runs.jsonl   (32 px only: --epochs 12 or 20, --low 0)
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
p.add_argument("--target", type=float, default=0.0)  # keep SIGReg at target * E_null by dual ascent on log lam, 0 = off
p.add_argument("--eta", type=float, default=1e-3)    # dual step per iteration
p.add_argument("--tmax", type=float, default=3.0)    # upper end of the knots
p.add_argument("--low", type=int, default=0)   # first LOW epochs on 16 px views (2 x 2 average of the 32 px views)
p.add_argument("--time", action="store_true")
p.add_argument("--seed", type=int, default=0)
p.add_argument("--data", default=str(Path(__file__).resolve().parents[2] / "data"))
p.add_argument("--out", default="results.jsonl")
p.add_argument("--subset", type=int, default=0)   # first images only, for a quick check
args = p.parse_args()
dev = "mps" if torch.backends.mps.is_available() else "cpu"
torch.set_num_threads(1)
torch.manual_seed(args.seed)

# ---------------- data (CIFAR-10 python batches, cached as uint8 tensors) ----------------
def load_cifar(root):
    root = Path(root); root.mkdir(parents=True, exist_ok=True)
    d = root / "cifar-10-batches-py"
    if not d.exists():
        tgz = root / "cifar-10-python.tar.gz"
        if not tgz.exists():
            urllib.request.urlretrieve("https://www.cs.toronto.edu/~kriz/cifar-10-python.tar.gz", tgz)
        with tarfile.open(tgz) as t:
            t.extractall(root, filter="data")
    def read(names):
        xs, ys = [], []
        for n in names:
            with open(d / n, "rb") as f:
                b = pickle.load(f, encoding="bytes")
            xs.append(torch.tensor(b[b"data"]).view(-1, 3, 32, 32)); ys += b[b"labels"]
        return torch.cat(xs), torch.tensor(ys)
    return read([f"data_batch_{i}" for i in range(1, 6)]), read(["test_batch"])
(xtr, ytr), (xte, yte) = load_cifar(args.data)
if args.subset:
    xtr, ytr = xtr[:args.subset], ytr[:args.subset]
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
net.conv1 = nn.Conv2d(3, 64, 3, 1, 1, bias=False); net.maxpool = nn.Identity(); net.fc = nn.Identity()
proj = torchvision.ops.MLP(512, [2048, 2048, args.proj], norm_layer=nn.BatchNorm1d)
probe = nn.Sequential(nn.LayerNorm(512), nn.Linear(512, 10))
net, proj, probe = net.to(dev), proj.to(dev), probe.to(dev)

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

opt = torch.optim.AdamW([{"params": list(net.parameters()) + list(proj.parameters()), "lr": 2e-3, "weight_decay": 5e-4},
                         {"params": probe.parameters(), "lr": 1e-3, "weight_decay": 1e-7}])
spe = len(xtr) // args.bs; total = spe * args.epochs
sched = torch.optim.lr_scheduler.SequentialLR(opt, [torch.optim.lr_scheduler.LinearLR(opt, 0.01, total_iters=spe),
    torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=total - spe, eta_min=1e-3)], milestones=[spe])

def eff_rank(f):
    f = f - f.mean(0); s = torch.linalg.svdvals(f.float().cpu()) ** 2
    q = s / s.sum(); q = q[q > 0]
    return math.exp(-(q * q.log()).sum().item())

@torch.no_grad()
def feats(X):
    return torch.cat([net(norm(X[i:i + 1000])) for i in range(0, len(X), 1000)])

@torch.enable_grad()
def linear_probe(ftr, fte, seed):
    """Logistic regression on standardized frozen features: Adam, 100 epochs, batch 1024, lr 1e-3, wd 1e-6."""
    mu, sd = ftr.mean(0), ftr.std(0) + 1e-6
    a, b = (ftr - mu) / sd, (fte - mu) / sd
    g = torch.Generator(device="cpu").manual_seed(seed)
    clf = nn.Linear(512, 10).to(dev); o = torch.optim.Adam(clf.parameters(), lr=1e-3, weight_decay=1e-6)
    y = ytr.to(dev)
    for _ in range(100):
        perm = torch.randperm(len(a), generator=g).to(dev)
        for i in range(0, len(a), 1024):
            j = perm[i:i + 1024]; o.zero_grad(); F.cross_entropy(clf(a[j]), y[j]).backward(); o.step()
    with torch.no_grad():
        return (clf(b).argmax(1).cpu() == yte).float().mean().item()

@torch.no_grad()
def evaluate():
    net.eval(); proj.eval(); probe.eval()
    ftr, fte = feats(xtr), feats(xte)
    online = (probe(fte).argmax(1).cpu() == yte).float().mean().item()
    a, b = F.normalize(ftr, dim=1), F.normalize(fte, dim=1); ytr_d, correct = ytr.to(dev), 0
    for i in range(0, len(b), 500):
        w, idx = (b[i:i + 500] @ a.T).topk(20, dim=1)
        votes = torch.zeros(len(idx), 10, device=dev).scatter_add_(1, ytr_d[idx], (w / 0.07).exp())
        correct += (votes.argmax(1).cpu() == yte[i:i + 500]).sum().item()
    zte = torch.cat([proj(fte[i:i + 1000]) for i in range(0, len(fte), 1000)])
    # cluster diagnostics on batches of N = bs test projections, as the regularizers see them in training
    gen = torch.Generator(device="cpu").manual_seed(1234)
    rt, sg, sg0 = [], [], []
    for _ in range(20):
        zb = zte[torch.randperm(len(zte), generator=gen)[:args.bs].to(dev)]
        rt.append(R_t(zb, args.t).item()); sg.append(sigreg(zb[None]).item())
        sg0.append(sigreg(torch.randn_like(zb)[None]).item())
    # same batches after whitening: isolates cluster structure from anisotropy
    zc = zte - zte.mean(0); C = zc.T @ zc / (len(zc) - 1)
    ev, U = torch.linalg.eigh(C.cpu()); Wh = (U / ev.clamp_min(1e-8).sqrt()).to(dev) @ U.T.to(dev)
    zw = zc @ Wh
    rtw = [R_t(zw[torch.randperm(len(zw), generator=gen)[:args.bs].to(dev)], args.t).item() for _ in range(20)]
    rt_gauss = sum(R_t(torch.randn(args.bs, args.proj, device=dev), args.t).item() for _ in range(20)) / 20
    lin = linear_probe(ftr, fte, args.seed)
    net.train(); proj.train(); probe.train()
    evs = ev.flip(0)
    return {"linear": lin, "online": online, "knn": correct / len(xte),
            "R_t": sum(rt) / 20, "R_t_white": sum(rtw) / 20, "R_t_gauss": rt_gauss, "R_t_unif": R_t_uniform(args.t, args.proj),
            "sigreg_test": sum(sg) / 20, "sigreg_null": sum(sg0) / 20,
            "erank_backbone": eff_rank(ftr), "erank_proj": eff_rank(zte), "spec": (evs / evs.sum()).tolist()}

if args.time:
    for px in (16, 32):
        for it in range(40):
            if it == 10: torch.mps.synchronize(); t0 = time.time()
            xb = xtr[torch.randint(len(xtr), (args.bs,), device=dev)]; vw = torch.cat([augment(xb) for _ in range(args.V)]); emb = net(F.avg_pool2d(vw, 2) if px == 16 else vw); z = proj(emb).view(args.V, args.bs, -1)
            loss = (1 - args.lam) * (z.mean(0) - z).square().mean() + args.lam * sigreg(z); opt.zero_grad(set_to_none=True); loss.backward(); opt.step()
        torch.mps.synchronize(); print(px, "px: %.3f s per step, %.2f min per epoch" % ((time.time() - t0) / 30, (time.time() - t0) / 30 * spe / 60), flush=True)
    raise SystemExit
t0 = time.time(); lam = args.lam; log = {"lam": [], "ratio": []}
for ep in range(args.epochs):
    lam_sum, ratio_sum = 0.0, 0.0
    perm = torch.randperm(len(xtr), device=dev)
    for it in range(spe):
        xb = xtr[perm[it * args.bs:(it + 1) * args.bs]]; yb = ytr[perm[it * args.bs:(it + 1) * args.bs].cpu()].to(dev)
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
        probe_loss = F.cross_entropy(probe(emb.detach()), yb.repeat(args.V))
        opt.zero_grad(set_to_none=True); (loss + probe_loss).backward(); opt.step(); sched.step()
    log["lam"].append(lam_sum / spe); log["ratio"].append(ratio_sum / spe)
    print(f"epoch {ep + 1}/{args.epochs} lam {log['lam'][-1]:.4f} S/E0 {log['ratio'][-1]:.2f} loss {loss.item():.4f} inv {inv.item():.4f} reg {reg.item():.4f} "
          f"probe {probe_loss.item():.3f} {(time.time() - t0) / 60:.1f} min", flush=True)
train_min = (time.time() - t0) / 60
res = evaluate()
if args.low:   # the same linear probe with train and test images at 16 px
    net.eval()
    with torch.no_grad():
        lo = [torch.cat([net(F.avg_pool2d(norm(X[i:i + 1000]), 2)) for i in range(0, len(X), 1000)]) for X in (xtr, xte)]
    res["linear16"] = linear_probe(*lo, args.seed)
res = res | vars(args) | {"train_minutes": train_min, "E_null": E_NULL, "log": log}
print(json.dumps({k: v for k, v in res.items() if k != "spec"}))
with open(args.out, "a") as f:
    f.write(json.dumps(res) + "\n")
