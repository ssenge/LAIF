"""P = G + eps psi_s(x) sin(R x_1) in d = 2, G = N(0, I): the averaged statistic S_w (Gaussian weight) decays like
exp(-c R^2) while the entropy gap h(G) - h(P) tends to a positive limit (Jensen on x log x over the phase)."""
import numpy as np

s = 0.6; eps = 0.9 * s**2; h = 0.01
x = np.arange(-8, 8, h); X, Y = np.meshgrid(x, x, indexing="ij")
g = np.exp(-(X**2 + Y**2) / 2) / (2 * np.pi); psi = np.exp(-(X**2 + Y**2) / (2 * s**2)) / (2 * np.pi * s**2)
assert (eps * psi <= g + 1e-15).all()
ent = lambda p: -(p * np.log(np.maximum(p, 1e-300))).sum() * h * h
hG = ent(g)
# phase-averaged limit: E_phi of -(g + eps psi cos phi) log(.)
phis = np.linspace(0, 2 * np.pi, 64, endpoint=False)
lim = hG - np.mean([ent(g + eps * psi * np.cos(p)) for p in phis])
c = s**2 / (2 * s**2 + 1)
gaps = []
for R in [2, 4, 6, 8, 10]:
    p = g + eps * psi * np.sin(R * X)
    assert abs(p.sum() * h * h - 1) < 1e-3 and (p >= 0).all()
    gaps.append(hG - ent(p))
    print(f"R={R:2d} entropy gap={gaps[-1]:.5f}  S_w bound ~ eps^2 exp(-cR^2)={eps**2 * np.exp(-c * R**2):.2e}")
print(f"phase-averaged limit {lim:.5f}")
assert min(gaps[2:]) > 0.5 * lim > 0 and abs(gaps[-1] - lim) < 0.1 * lim
print("ok")
