"""Adam in a block-wise random orthogonal basis: w = w0 + Q u (Q block diagonal, blocks inside each tensor), Adam on u. block=1 is plain Adam.
usage: rotadam.py <task> <method:block> <seeds> <lrs> <steps> <target>   task in {c16, cnn, mlp}; method in {rot, adam, sgd}"""
import json, sys, time, math, torch
sys.path.insert(0, "."); from lopt import *
guard(); dev = "mps"
task, meth, seeds, lrs, steps, target = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3].split(",")], [float(x) for x in sys.argv[4].split(",")], int(sys.argv[5]), float(sys.argv[6])
method, _, bs_ = meth.partition(":"); B = int(bs_) if bs_ else 1
class MLP(nn.Module):
    def __init__(s): super().__init__(); s.a = nn.Linear(3072, 256); s.b = nn.Linear(256, 10)
    def forward(s, x): return s.b(F.relu(s.a(x.flatten(1))))
def build(seed):
    torch.manual_seed(seed); return {"c16": C16, "cnn": CNN, "mlp": MLP}[task]()
def blocks(m, B, seed):
    """group the orthogonal blocks by size: {size: (Q (k,b,b), idx (k,b))}; blocks never cross tensor borders"""
    g = torch.Generator().manual_seed(seed + 99); groups = {}; off = 0
    for v in m.state_dict().values():
        n = v.numel(); pos = 0
        while pos < n:
            b = min(B, n - pos); groups.setdefault(b, []).append(torch.arange(off + pos, off + pos + b)); pos += b
        off += n
    out = {}
    for b, lst in groups.items():
        Q, R = torch.linalg.qr(torch.randn(len(lst), b, b, generator=g)); Q = Q * torch.sign(torch.diagonal(R, dim1=1, dim2=2))[:, None, :]
        out[b] = (Q.to(dev), torch.stack(lst).to(dev))
    return out
tr, te = data(dev)
if task == "mlp": tr = (tr[0].flatten(1), tr[1]); te = (te[0].flatten(1), te[1])
if task == "mlp":
    class Wrap(nn.Module): pass
results = {}
for seed in seeds:
    m = build(seed); w0 = torch.cat([p.detach().flatten() for p in m.state_dict().values()]).to(dev); m = m.to(dev)
    grp = blocks(m, B, seed) if method == "rot" else None
    for lr in lrs:
        u = torch.zeros_like(w0).requires_grad_(True) if method == "rot" else w0.clone().requires_grad_(True)
        opt = torch.optim.SGD([u], lr=lr, momentum=0.9) if method == "sgd" else torch.optim.Adam([u], lr=lr)
        def wfun():
            if method != "rot": return u
            d = torch.zeros_like(u)
            for b, (Q, idx) in grp.items(): d = d.index_put((idx.flatten(),), torch.einsum("kij,kj->ki", Q, u[idx]).flatten())
            return w0 + d
        X, Y = tr; it = batches(len(X), 128, seed); t0 = time.time(); hit = None; best = 0
        for s in range(1, steps + 1):
            bt = next(it).to(dev); w = wfun()
            loss = F.cross_entropy(functional_call(m, unflat(m, w), (X[bt],)), Y[bt]); opt.zero_grad(); loss.backward(); opt.step()
            if s % 25 == 0:
                with torch.no_grad(): a = test_acc(m, wfun(), te)
                best = max(best, a)
                if a >= target: hit = s; break
        results[f"{seed}_{lr}"] = {"hit": hit, "sec": time.time() - t0, "steps": s, "best": best, "sec_per_step": (time.time() - t0) / s}
        print(task, meth, seed, lr, results[f"{seed}_{lr}"], flush=True)
json.dump(results, open(f"{HERE}/../results/rot_{task}_{meth.replace(':', '')}_{sys.argv[3].replace(',', '-')}.json", "w"), indent=1)
