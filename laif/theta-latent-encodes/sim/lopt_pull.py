"""Pullback geometry of the Theta decoder at S(z0) for the C10-16 CNN init: per-layer gains and the top of the spectrum of J (dw/dz)."""
import json, sys, math, torch
sys.path.insert(0, "."); from lopt import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
seed = int(sys.argv[1]); torch.manual_seed(0)
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); ae = pipe.model.autoencoder
for p in pipe.model.parameters(): p.requires_grad_(False)
SH = math.sqrt(128); shell = lambda z: z * (SH / z.norm(dim=-1, keepdim=True).clamp_min(1e-8))
m0, w0 = init_w(seed); sd = {k: v.detach().cpu() for k, v in m0.state_dict().items()}; L = lape_for(pipe, m0)
win = pipe.prepare_state(sd, L)[0]; T = 126; tok, pos, mask = win.tokens[:T], win.pos[:T], win.mask[:T]; sig = {k: v[:T] for k, v in win.signals.items()}
ids = torch.arange(T * 256, dtype=torch.float32).view(T, 256); rec = pipe.tokenizer.detokenize(ids, mask, pos, sd)
idx = torch.cat([v.flatten() for v in rec.values()]).long().to(dev)
posd = pos.to(dev)[None]; s = {k: v.to(dev)[None] for k, v in sig.items()}
conds = ae._conditions("decoder", ae._prepare_signals(s, "decoder", 1))
dec = lambda z: ae.decoder(z[None], posd, conds)[0].flatten()[idx]
z0 = pipe.model.encode([tok], [pos], signals=[sig])[0].to(dev)
sizes = [(k, v.numel()) for k, v in m0.state_dict().items()]; offs = {}; o = 0
for k, n in sizes: offs[k] = (o, o + n); o += n
eps = 0.02; g2 = torch.zeros(len(w0), device=dev); P = 24
with torch.no_grad():
    for _ in range(P):
        v = torch.randn_like(z0); dw = (dec(shell(z0 + eps * v)) - dec(shell(z0 - eps * v))) / (2 * eps); g2 += dw ** 2 / P
gains = {k: float(g2[a:b].mean().sqrt()) for k, (a, b) in offs.items()}; fro2 = float(g2.sum())
print("per-key rms gain dw/dz (per unit rms dz):", {k: round(v, 4) for k, v in gains.items()}, flush=True)
# randomized SVD of J: range finder with FD jvp, then exact vjp
k = 96; Om = torch.randn(k, T, 128, device=dev); Y = []
with torch.no_grad():
    for i in range(k): Y.append((dec(shell(z0 + eps * Om[i])) - dec(shell(z0 - eps * Om[i]))) / (2 * eps))
Q, _ = torch.linalg.qr(torch.stack(Y, 1).cpu()); Q = Q.to(dev)               # (n_w, k)
BT = []
for i in range(k):
    z = z0.clone().requires_grad_(True); out = dec(shell(z)); (out * Q[:, i]).sum().backward(); BT.append(z.grad.flatten().clone())
B = torch.stack(BT, 0)                                                     # (k, T*128) = (Qt J)
Ub, S, Vh = torch.linalg.svd(B.cpu(), full_matrices=False); sv = [float(x) for x in S]
U = (Q.cpu() @ Ub)                                                           # approx left singular vectors of J in weight space
torch.save({"U": U, "S": S, "Vh": Vh, "z0": z0.cpu(), "w0": w0}, f"{ROOT}/pull_{seed}.pt")
w0n = w0 / w0.norm(); cos = lambda a, b: float((a / a.norm()) @ (b / b.norm()))
diag = {}
for r in range(5):
    u = U[:, r]; row = {"sigma": sv[r], "cos_w0": cos(u, w0)}
    for k, (a, b) in offs.items():
        row[f"frac_energy_{k}"] = float((u[a:b] ** 2).sum()); row[f"cos_ones_{k}"] = cos(u[a:b], torch.ones(b - a)) if float((u[a:b] ** 2).sum()) > 1e-6 else 0.0
    diag[r] = row
print("top-5 left singular vectors: cos with w0 and energy per key", json.dumps({r: {k: round(v, 3) for k, v in d.items() if k in ("sigma", "cos_w0") or k.startswith("frac_energy")} for r, d in diag.items()}), flush=True)
print("top singular values of J:", [round(x, 3) for x in sv[:10]], "... sigma_96:", round(sv[-1], 3), flush=True)
print("||J||_F^2:", round(fro2 * 0 + float(g2.sum()), 3), " sigma_1^2:", round(sv[0] ** 2, 3), " stable rank ||J||_F^2/sigma_1^2:", round(float(g2.sum()) / sv[0] ** 2, 2) if True else 0)
json.dump({"seed": seed, "gains": gains, "sv_top96": sv, "fro2": fro2, "eps": eps, "probes": P, "diag": diag}, open(HERE + f"/../results/pull_{seed}.json", "w"), indent=1)
