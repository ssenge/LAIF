"""Share f_H of the encoder output H (CLS vector before the projector) that varies between frames, f_H = tr Cov(H) / E|H|^2,
and the same for the projected latent Z, on 1024 random TwoRoom frames at 64 px. CPU, one core.
Usage: STABLEWM_HOME=... LEWM_DIR=... python encoder_share.py NAME [NAME ...]   (checkpoint folders written by run.sh, clean task)
"""
import json, sys
import numpy as np, torch
import train_b2, distract  # noqa: F401  (puts the LeWM code on the path)
import utils as lewm_utils, stable_worldmodel as swm
torch.set_num_threads(1); assert distract.AMP == 0   # B2_DISTRACT unset

def stats(X):
    """varying share and effective rank (exponential of the spectral entropy of the covariance)"""
    X = X.double(); C = X - X.mean(0); p = torch.linalg.svdvals(C).pow(2); f = float(p.sum() / X.pow(2).sum()); p = p / p.sum(); p = p[p > 0]
    return f, float(torch.exp(-(p * p.log()).sum()))

g = torch.randn(200000, 4, generator=torch.Generator().manual_seed(0)); g[:, 0] += 3
assert abs(stats(g)[0] - 4 / 13) < .01 and abs(stats(g)[1] - 4) < .01
data = swm.data.load_dataset("tworoom.h5", num_steps=1, frameskip=1, keys_to_load=["pixels"], keys_to_cache=[])
pre = lewm_utils.get_img_preprocessor("pixels", "pixels", 64)
rows = np.sort(np.random.default_rng(20261222).choice(len(data), 1024, replace=False))
x = torch.stack([pre(data[int(i)])["pixels"][0] for i in rows])
for name in sys.argv[1:]:
    m = swm.wm.utils.load_pretrained(name).eval()
    with torch.no_grad():
        H = torch.cat([m.encoder(b, interpolate_pos_encoding=True).last_hidden_state[:, 0] for b in x.split(128)]); Z = m.projector(H)
    (fH, rH), (fZ, rZ) = stats(H), stats(Z)
    print(json.dumps(dict(run=name, f_H=round(fH, 6), rank_H=round(rH, 2), f_Z=round(fZ, 4), rank_Z=round(rZ, 2))), flush=True)
