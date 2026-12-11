"""Per-latent-token Frobenius gain ||J_t||_F of the Theta decoder at S(z0) (Hutchinson, finite differences); saves results/tokgain_<seed>.json."""
import json, sys, math, torch
sys.path.insert(0, "."); from lopt import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); ae = pipe.model.autoencoder
for p in pipe.model.parameters(): p.requires_grad_(False)
SH = math.sqrt(128); shell = lambda z: z * (SH / z.norm(dim=-1, keepdim=True).clamp_min(1e-8))
for seed in [int(x) for x in sys.argv[1].split(",")]:
    torch.manual_seed(0); m0, w0 = init_w(seed); sd = {k: v.detach().cpu() for k, v in m0.state_dict().items()}; L = lape_for(pipe, m0)
    win = pipe.prepare_state(sd, L)[0]; T = 126; tok, pos, mask = win.tokens[:T], win.pos[:T], win.mask[:T]; sig = {k: v[:T] for k, v in win.signals.items()}
    ids = torch.arange(T * 256, dtype=torch.float32).view(T, 256); rec = pipe.tokenizer.detokenize(ids, mask, pos, sd)
    idx = torch.cat([v.flatten() for v in rec.values()]).long().to(dev)
    posd = pos.to(dev)[None]; s = {k: v.to(dev)[None] for k, v in sig.items()}; conds = ae._conditions("decoder", ae._prepare_signals(s, "decoder", 1))
    dec = lambda z: ae.decoder(z[None], posd, conds)[0].flatten()[idx]
    z0 = pipe.model.encode([tok], [pos], signals=[sig])[0].to(dev); eps = 0.02; P = 4; fro = torch.zeros(T); own = torch.zeros(T)
    tok_of_w = (idx // 256)
    with torch.no_grad():
        for t in range(T):
            acc = 0.0; acc_own = 0.0
            for _ in range(P):
                v = torch.zeros_like(z0); v[t] = torch.randn(128, device=dev); dw = (dec(shell(z0 + eps * v)) - dec(shell(z0 - eps * v))) / (2 * eps)
                acc += float((dw ** 2).sum()) / P; acc_own += float((dw[tok_of_w == t] ** 2).sum()) / P
            fro[t] = math.sqrt(acc); own[t] = math.sqrt(acc_own)
    print(seed, "token Frobenius gain: median", float(fro.median()), "max", float(fro.max()), "min", float(fro.min()), "frac of energy on own weights", float((own ** 2).sum() / (fro ** 2).sum()), flush=True)
    json.dump({"fro": fro.tolist(), "own": own.tolist(), "tok_of_w": tok_of_w.cpu().tolist(), "idx": idx.cpu().tolist()}, open(HERE + f"/../results/tokgain_{seed}.json", "w"))
