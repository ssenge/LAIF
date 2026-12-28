"""Section 14: random (k_x,k_y,k_xy) and random steps, very unequal ones included; every pair must fall in a covered case. Also the smoothing step near a data point."""
import numpy as np
from cycle import Fun
rng = np.random.default_rng(3)
n = 2_000_000
kx, ky = 4 * 10 ** rng.uniform(0, 7, n), 4 * 10 ** rng.uniform(0, 7, n); kxy = 10 ** rng.uniform(-2, 9, n)
ks = np.minimum(np.minimum(kx, ky), kxy); last = 12 / (kxy * ks**.25); rs = np.minimum(np.minimum(2 / kx, 2 / ky), last)
assert rs.max() <= .5 and ((1 / rs) * 16 >= (kx + ky + kxy * ks**.25) * (1 - 1e-12)).all()
# steps in units of mu: u = a mu_x, v = b mu_y; half of them log-uniform in the whole box [r*, 2/k], half exactly on its lower edges
def draw(k): return np.exp(rng.uniform(np.log(rs), np.log(np.maximum(2 / k, rs))))
u, v = draw(kx), draw(ky); e = rng.integers(0, 4, n); u = np.where(e == 1, rs, u); v = np.where(e == 2, rs, v)
K = (rs == last) & (u * kx <= 2) & (v * ky <= 2); t = np.sqrt(u * v) * kxy
out = ~K; assert ((u * kx >= 2 * (1 - 1e-12)) | (v * ky >= 2 * (1 - 1e-12)) | (np.minimum(u, v) <= rs * (1 + 1e-12)))[out].all()
big = K & (t >= 2); assert ((2 - u) * (2 - v) - t**2 < 0)[big].all()
sm = K & (t <= 2); Lam = np.minimum(np.minimum(u * kx / 2, v * ky / 2), t); q = (t / 10) ** 4 * Lam / np.maximum(u, v)
print("pairs in K:", K.sum(), " t>=2:", big.sum(), " t<=2:", sm.sum(), " min of (t/10)^4 Lam / max(a mu_x, b mu_y) on t<=2:", q[sm].min(),
      " most unequal steps there:", np.exp(np.abs(np.log(u / v))[sm].max()))
assert sm.sum() > 1000 and q[sm].min() >= 1
# the constants k for which K is non-empty at all when k_x = k_y = k_xy = k
print("equal constants: last term is the smallest from k =", next(k for k in range(4, 10**5) if 12 / k**1.25 < 2 / k))
# smoothing: average of grad phi0 over a symmetric cloud in the ball of radius R/2 around z, |z - z_j| < R/2
for par in ((2, 2, 2), (2, .3, 1.2)):
    M = (par[2] / 10) ** 4 * min(par[0] / 2, par[1] / 2, par[2]); s = Fun(*par, M, M); R = s.radius()
    for j in (0, s.N):
        z = np.r_[s.X[:, j], s.Y[:, j]]; d = rng.normal(size=4); z = z + .49 * R * d / np.linalg.norm(d); g = np.r_[s.grad(z)[:2]]
        cl = rng.normal(size=(100, 4)); cl *= (.5 * R * rng.uniform(size=100) ** .25 / np.linalg.norm(cl, axis=1))[:, None]
        m = np.mean([np.r_[s.grad(z + c)[:2]] for c in np.r_[cl, -cl]], axis=0); assert np.abs(m - g).max() < 1e-11
print("smoothing keeps the gradient near the data points")
