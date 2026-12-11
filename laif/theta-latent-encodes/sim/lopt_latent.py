"""Latent optimisation (blog protocol: w = w0 + dec(S(z)) - dec(S(z0)), Adam on z, shell constraint) vs Adam on weights, plus a random-linear-decoder control.
usage: lopt_latent.py <variant> <seed list> <lrs> <steps> <target>; variant in {theta, randG, probe}"""
import json, sys, time, math, torch
sys.path.insert(0, "."); from lopt import *
guard(); dev = "mps"
from theta import WeightSpacePipeline
variant, seeds, lrs, steps, target = sys.argv[1], [int(x) for x in sys.argv[2].split(",")], [float(x) for x in sys.argv[3].split(",")], int(sys.argv[4]), float(sys.argv[5])
tr, te = data(dev)
pipe = WeightSpacePipeline.from_pretrained(THETA, **KW).to(dev); ae = pipe.model.autoencoder
for p in pipe.model.parameters(): p.requires_grad_(False)
SH = math.sqrt(128)
shell = lambda z: z * (SH / z.norm(dim=-1, keepdim=True).clamp_min(1e-8))
def setup(m):
    sd = {k: v.detach().cpu() for k, v in m.state_dict().items()}; L = lape_for(pipe, m)
    wins = pipe.prepare_state(sd, L); assert len(wins) == 1
    w = wins[0]; valid = w.mask.any(-1); T = int(valid.sum()); assert T == 126, T
    tok, pos, mask = w.tokens[:T], w.pos[:T], w.mask[:T]; sig = {k: v[:T] for k, v in w.signals.items()}
    ids = torch.arange(T * 256, dtype=torch.float32).view(T, 256); rec = pipe.tokenizer.detokenize(ids, mask, pos, sd)
    idx = torch.cat([v.flatten() for v in rec.values()]).long().to(dev)
    return sd, tok, pos, sig, idx, T
def dec_fn(pos, sig, T):
    posd = pos.to(dev)[None]; s = {k: v.to(dev)[None] for k, v in sig.items()}
    prepared = ae._prepare_signals(s, "decoder", 1); conds = ae._conditions("decoder", prepared)
    return lambda z: ae.decoder(z[None], posd, conds)[0]
results = {}
for seed in seeds:
    m0, w0 = init_w(seed); m = m0.to(dev); w0d = w0.to(dev)
    if variant in ("theta", "probe"):  # adam/randG skip the encoder
        sd, tok, pos, sig, idx, T = setup(m0); dec = dec_fn(pos, sig, T)
        z0 = pipe.model.encode([tok], [pos], signals=[sig])[0].to(dev)            # (T,128), unpadded encoding
        with torch.no_grad():
            d0 = dec(shell(z0)).flatten()[idx]; rt = (d0 - w0d).norm() / w0d.norm()
        print(f"seed {seed}: T={T} z0 norm mean {float(z0.norm(dim=-1).mean()):.2f} roundtrip rel err (shell) {float(rt):.3f}", flush=True)
        if variant == "probe":   # Jacobian gain of the decoder at S(z0): E ||J d|| / ||d|| for random d, finite differences
            gs = []
            for _ in range(8):
                d = torch.randn_like(z0); d = d / d.norm() * 0.01 * z0.norm()
                with torch.no_grad(): gs.append(float(((dec(shell(z0 + d)).flatten()[idx] - d0).norm() / d.norm())))
            print("jacobian gain", gs, flush=True); results[seed] = {"gain": gs, "rt": float(rt)}; continue
    if variant in ("randGT", "adamTok", "adamTokShuf"):
        tg = json.load(open(f"{HERE}/../results/tokgain_{seed}.json")); fro = torch.tensor(tg["fro"], device=dev); tow = torch.tensor(tg["tok_of_w"], device=dev); gidx = torch.tensor(tg["idx"], device=dev)
        if variant == "adamTokShuf": fro = fro[torch.randperm(len(fro), generator=torch.Generator().manual_seed(seed)).to(dev)]
        sc = (fro / fro.median())[tow]                                    # per-weight lr multiplier from the token gain
    for lr in lrs:
        z = (z0.clone() if variant == "theta" else w0d.clone() * 0 if variant in ("adamTok", "adamTokShuf") else w0d.clone() if variant in ("adam", "sgd", "adamb95") else torch.zeros(126, 128, device=dev)).requires_grad_(True)
        if variant in ("adam", "sgd", "adamb95"):
            def stepfn(s, final=False): return z
        elif variant in ("adamTok", "adamTokShuf"):
            def stepfn(s, final=False): return w0d + sc * z
        elif variant == "randGT":
            R = torch.randn(126, 256, 128, generator=torch.Generator().manual_seed(seed + 11)).to(dev) * (fro / math.sqrt(256 * 128))[:, None, None]
            def stepfn(s, final=False): return w0d + torch.einsum("tij,tj->ti", R, z).flatten()[gidx]
        elif variant == "theta":
            def stepfn(s, final=False):
                zz = shell(z); return w0d + dec(zz).flatten()[idx] - d0
        else:
            g = torch.Generator(device="cpu").manual_seed(seed + 7); gain = float(os.environ.get("RANDG_GAIN", "1.0"))
            G = (torch.randn(14666, 126 * 128, generator=g) * (gain / math.sqrt(14666))).to(dev)
            def stepfn(s, final=False): return w0d + G @ z.flatten()
        opt = torch.optim.SGD([z], lr=lr, momentum=0.9) if variant == 'sgd' else torch.optim.Adam([z], lr=lr, betas=(0.9, 0.95)) if variant == 'adamb95' else torch.optim.Adam([z], lr=lr)
        def hold(s):
            if variant == "theta" and s <= 1500:
                with torch.no_grad(): z.copy_(shell(z))
        X, Y = tr; it = batches(len(X), 128, seed); t0 = time.time(); hit = None; hist = []
        for s in range(1, steps + 1):
            b = next(it).to(dev); w = stepfn(s)
            loss = F.cross_entropy(functional_call(m, unflat(m, w), (X[b],)), Y[b]); opt.zero_grad(); loss.backward(); opt.step(); hold(s)
            if s % 25 == 0:
                with torch.no_grad(): a = test_acc(m, stepfn(s, True), te)
                hist.append((s, a))
                if a >= target: hit = s; break
        results[f"{seed}_{lr}"] = {"hit": hit, "sec": time.time() - t0, "steps": s, "best": max(a for _, a in hist), "sec_per_step": (time.time() - t0) / s}
        print(variant, seed, lr, results[f"{seed}_{lr}"], flush=True)
json.dump(results, open(f"{HERE}/../results/lopt_{variant}{TAG}_{sys.argv[2].replace(',', '-')}_{sys.argv[3].replace(',', '-')}.json", "w"), indent=1)
