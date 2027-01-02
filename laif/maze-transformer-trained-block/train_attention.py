"""train_attention.py <seed> <out.pt> [index of the last update, at least 8] [step size]: query and key weights from random values. Loss: cross-entropy on the cell that each head of
the written network reads, plus a hinge on the lead of that cell. The states come from 24 corridor mazes. Training runs in whitened input coordinates (a fixed
change of basis computed from these states) and the weights are multiplied back at the end, so the network keeps its form.
Used: python train_attention.py S attention_S.pt 6000 1e-1   for S = 11, 12, 13. Needs a Mac with an Apple GPU."""
import sys, os, math, time, random, torch
import maze_net as T
torch.set_num_threads(1); dev = torch.device("mps"); SEED = int(sys.argv[1]); U = int(sys.argv[3]) if len(sys.argv) > 3 else 10000; LR = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-2
n, N, GAP, W = 30, 900, 30.0, T.load_written(); torch.manual_seed(SEED); rng = random.Random(5000 + SEED); tgt = T.aux_table(W, n).to(dev); S = []
for x, _, _ in T.make_mazes(24, n, rng):
    _, L, tr = T.wrun(W, torch.tensor(x)[None], n, keep=True); S += [tr[t][0] for t in rng.sample(range(L), 10)]
S = torch.stack(S).double(); C = S.reshape(-1, 35)[:, :4]; e, V = torch.linalg.eigh(C.T @ C / len(C)); A = torch.zeros(35, 15, dtype=torch.float64)
A[:4, :4] = V / e.sqrt(); A[range(4, 15), range(4, 15)] = 0.3  # training input = state @ A: position numbers whitened, flags times 0.3
Z = (S @ A).float().to(dev); d = Z.shape[-1]; A = A.float(); Z, Zh = Z[:200], Z[200:]  # the last 40 states (4 mazes) are held out
wq, wk = (torch.nn.Parameter(torch.randn(d, 32, device=dev) * d ** -.5) for _ in range(2)); opt = torch.optim.Adam([wq, wk], lr=LR, betas=(0.9, 0.95)); t0 = time.time()
def score(z):
    q, k = ((z @ w).view(len(z), N, T.NH, T.DK).transpose(1, 2) for w in (wq, wk)); s = q @ k.transpose(-1, -2) / math.sqrt(T.DK)
    i = tgt.expand(len(z), -1, -1)[..., None]; return s, s.gather(3, i)[..., 0] - s.scatter(3, i, -1e9).amax(-1)
@torch.no_grad()
def rep(z):
    g, l, w = 1e9, 0., 0
    for h in z.split(20): s, r = score(h); g = min(g, float(r.min())); w += int((r <= 0).sum()); l = max(l, float((1 - s.softmax(-1).gather(3, tgt.expand(len(h), -1, -1)[..., None])).max()))
    return f"lead {g:.2f} wrong {w} leak {l:.1e}"
for i in range(U + 1):
    if i % (U // 8) == 0: print(f"{i} {(time.time() - t0) / 60:.1f} min | train {rep(Z)} | held out {rep(Zh)}", flush=True)
    z = Z[torch.randint(len(Z), (4,), device=dev)].clone()  # two of four states get random flags: where a head reads must not depend on them
    z[:2, :, 4:] = 0.3 * (torch.rand(2, N, 11, device=dev) < 0.3); s, r = score(z)
    loss = torch.nn.functional.cross_entropy(s.reshape(-1, N), tgt.expand(4, -1, -1).reshape(-1)) + (torch.relu(GAP - r) / GAP).mean()
    opt.param_groups[0]["lr"] = LR * min(1, (i + 1) / 200) * (0.003 + 0.997 * 0.5 * (1 + math.cos(math.pi * i / (U + 1)))); opt.zero_grad(); loss.backward(); opt.step()
m = T.Net(); sd = m.state_dict(); sd["wq"], sd["wk"] = A @ wq.detach().cpu(), A @ wk.detach().cpu(); torch.save({"model": sd}, sys.argv[2])
