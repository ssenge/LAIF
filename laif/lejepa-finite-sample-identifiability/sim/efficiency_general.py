"""General identity: for a Gaussian-divergence-free field v (div v - z.v = 0) the deformation family x = T_theta(z),
T_theta the flow of v, preserves N(0, I). Pair score at theta = 0:
  s = -rho [x'.v(x) + x.v(x') - rho (x.v(x) + x'.v(x'))] / (1 - rho^2),
and the derivative of the normalized LeJEPA loss l~ = |h - h'|^2 - (1 - rho)(|h|^2 + |h'|^2) along h = z + t v is
  g = 2 <dz, dv> - 2 (1 - rho)(z.v + z'.v') = (2 (1 - rho^2) / rho) s   (pointwise).
Hence Fisher information I_v = E s^2 = 2 rho^2 (1 - rho^{k-1}) |v|^2 / (1 - rho^2) for v of pure Hermite degree k,
and the whitened ERM is first-order efficient along v. Checks: (a) div_gamma v = 0 by finite differences for
v2 = (z1 z2, 1 - z1^2) (degree 2) and u = (r^2 - 4) J z (degree 3); (b) g = c s pointwise; (c) I_v by MC."""
import numpy as np
rng = np.random.default_rng(4)
def v2(z): return np.stack([z[:, 0] * z[:, 1], 1 - z[:, 0] ** 2], 1)
def u3(z): r2 = (z * z).sum(1); return np.stack([-(r2 - 4) * z[:, 1], (r2 - 4) * z[:, 0]], 1)
fields = {"v2": (v2, 2, 3.0), "u3": (u3, 3, 16.0)}
for name, (v, k, nv) in fields.items():
    z = rng.standard_normal((1000, 2)); e = 1e-5
    div = sum((v(z + e * np.eye(2)[i]) - v(z - e * np.eye(2)[i]))[:, i] / (2 * e) for i in range(2))
    assert np.abs(div - (z * v(z)).sum(1)).max() < 1e-6, name                      # (a)
    assert abs(np.mean((v(rng.standard_normal((10 ** 6, 2))) ** 2).sum(1)) - nv) / nv < 0.02, name
    for rho in (0.1, 0.6, 0.95):
        n = 10 ** 6; x = rng.standard_normal((n, 2)); xp = rho * x + np.sqrt(1 - rho ** 2) * rng.standard_normal((n, 2))
        vx, vxp = v(x), v(xp)
        s = -rho * ((xp * vx).sum(1) + (x * vxp).sum(1) - rho * ((x * vx).sum(1) + (xp * vxp).sum(1))) / (1 - rho ** 2)
        g = 2 * ((x - xp) * (vx - vxp)).sum(1) - 2 * (1 - rho) * ((x * vx).sum(1) + (xp * vxp).sum(1))
        assert np.allclose(g, 2 * (1 - rho ** 2) / rho * s), name                  # (b)
        I_mc, I_th = np.mean(s ** 2), 2 * rho ** 2 * (1 - rho ** (k - 1)) * nv / (1 - rho ** 2)
        print(f"{name} rho {rho}: I_mc {I_mc:.4g}  I_formula {I_th:.4g}")
        assert abs(I_mc / I_th - 1) < 0.05, (name, rho)                             # (c)
print("efficiency_general: Gaussian-divergence-free, g = (2(1-rho^2)/rho) s, I_v formula: ok")
