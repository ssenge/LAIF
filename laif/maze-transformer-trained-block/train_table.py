"""train_table.py <table.pt> <held_out.pt> <attention.pt> <out.pt> [updates] [step size] [seed]: value, output and MLP weights from random values (MLP
biases from 0) on the table of local situations. A cell reads exactly the four cells its heads are meant to read. Half of each batch draws situations evenly,
the other half draws from the rows with the largest errors. The loss is proportional to the squared amount by which an
error exceeds 0.15 (0.3 of half the distance between whole numbers), plus a small squared error.
Used: python train_table.py table.pt held_out.pt attention_S.pt seedS.pt 300000 3e-3 S"""
import sys, math, time, json, torch
import maze_net as T
torch.set_num_threads(1); dev = torch.device("mps" if torch.backends.mps.is_available() else "cpu"); av = sys.argv
U, LR, SEED = int(av[5]) if len(av) > 5 else 300000, float(av[6]) if len(av) > 6 else 3e-3, int(av[7]) if len(av) > 7 else 0
torch.manual_seed(SEED); BS, NAMES = 4096, ("wv", "wo", "w1", "b1", "w2", "b2")
def load(f):
    d = torch.load(f); X = d["X"].float().to(dev); s = d["sid"]; st = torch.searchsorted(s, torch.arange(len(d["mazes"])))
    return X, s, st.to(dev), torch.bincount(s).to(dev), d["mazes"]
X, sid, st, ct, mz = load(av[1]); Xv, sv, _, _, mv = load(av[2])
half = []
for j in range(35):
    u = X[:, 5, j].unique().cpu(); half.append(float((u[1:] - u[:-1]).min()) / 2 if len(u) > 1 else 0.5)
half = torch.tensor(half, device=dev); m = T.Net()
d0 = torch.load(av[3], map_location="cpu", weights_only=True)["model"]
m.load_state_dict({**m.state_dict(), **{k: d0[k] for k in ("wq", "wk")}})  # query and key from the first step, the other matrices random, biases 0
m.to(dev)
for k, p in m.named_parameters(): p.requires_grad_(k in NAMES)
def cell(x):
    v = (x[:, 1:5] @ m.wv).view(len(x), 4, T.NH, T.DK)
    h = x[:, 0] + torch.cat([v[:, i, i] for i in range(T.NH)], -1) @ m.wo
    return h + torch.relu(h @ m.w1 + m.b1) @ m.w2 + m.b2
@torch.no_grad()
def worst(Z): return torch.cat([((cell(z) - z[:, 5]) / half).abs().amax(1) for z in Z.split(65536)])
opts = [torch.optim.AdamW(m.parameters(), betas=(0.9, 0.95), lr=LR, weight_decay=0.0)]; hard, t0, log = None, time.time(), open(av[4] + ".jsonl", "w")
def report(i):
    a, b = worst(X).cpu(), worst(Xv).cpu(); ba, bb = a >= 1, b >= 1
    r = dict(step=i, min=round((time.time() - t0) / 60, 1), rows_bad=int(ba.sum()), sit_bad=len(sid[ba].unique()), of=len(mz), max=round(float(a.max()), 2),
             val_rows_bad=int(bb.sum()), val_sit_bad=len(sv[bb].unique()), val_of=len(mv), val_cells_bad=int(mv[sv[bb].unique()].sum()), near=int((a > .7).sum()))
    print(json.dumps(r), flush=True); log.write(json.dumps(r) + "\n"); log.flush()
for i in range(U):
    if i % 500 == 0: e = worst(X); hard = e.topk(20000).indices if len(e) > 20000 else torch.arange(len(e), device=dev)
    if i % max(1, U // 12) == 0: report(i)
    s = torch.randint(len(ct), (BS // 2,), device=dev); r1 = st[s] + (torch.rand(BS // 2, device=dev) * ct[s]).long()
    r2 = hard[torch.randint(len(hard), (BS // 2,), device=dev)]; z = X[torch.cat([r1, r2])]
    u = (cell(z) - z[:, 5]) / half; loss = (torch.relu(u.abs() - 0.3) ** 2).sum(1).mean() + 0.01 * (u ** 2).sum(1).mean()
    w = min(1, (i + 1) / 200) * (0.003 + 0.997 * 0.5 * (1 + math.cos(math.pi * i / U)))
    for o in opts:
        for g in o.param_groups: g["lr"] = LR * w
        o.zero_grad(set_to_none=True)
    loss.backward(); torch.nn.utils.clip_grad_norm_([p for p in m.parameters() if p.grad is not None], 1.0)
    for o in opts: o.step()
report(U); torch.save({"model": {k: v.cpu() for k, v in m.state_dict().items()}}, av[4])
