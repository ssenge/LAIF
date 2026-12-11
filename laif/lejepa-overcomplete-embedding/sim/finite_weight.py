"""Finite-weight LeJEPA, N = 1, M = 2: J = L + mu D with D the population SIGReg statistic for the Epps-Pulley weight
e^{-t^2/2}, i.e. a sliced MMD^2 with kernel e^{-(a-b)^2/2}:
  D(X) = E_theta [ E k(tX, tX') - 2 E e^{-(tX)^2/4}/sqrt 2 + 1/sqrt 3 ],  tX = theta . X  (up to the factor sqrt(2 pi)/2).
Families: collapse (z, 0); Hermite (z, (z^2-1)/sqrt 2); Hilbert (exactly normal, z not readable);
oscillating (z, g_{K,R}(z)): g = truncated-normal quantile of a K-period triangle wave of Phi(z) (z read out exactly)."""
import numpy as np, sys
from scipy.special import ndtr, ndtri
sys.path.insert(0, "sim"); from hilbert_rate import h as hilbert
rng = np.random.default_rng(0)
TH = np.linspace(0, np.pi, 48, endpoint=False); C = np.c_[np.cos(TH), np.sin(TH)]
def D(X, n=2500):
    X = X[:n]; P = X @ C.T                                  # (n, dirs)
    tot = 0.0
    for j in range(P.shape[1]):
        p = P[:, j]; d = p[:, None] - p[None, :]
        tot += np.exp(-d * d / 2).mean() - 2 * np.mean(np.exp(-p * p / 4)) / np.sqrt(2) + 1 / np.sqrt(3)
    return tot / P.shape[1]
def L(f, z, zp): return np.mean(np.sum((f(zp) - f(z)) ** 2, 1))
def osc(K, R):
    a, b = ndtr(-R), ndtr(R)
    def f(z):
        s = ndtr(z) * K; tri = 1 - np.abs(2 * (s - np.floor(s)) - 1)
        return np.c_[z, ndtri(a + tri * (b - a))]
    return f
fam = {"collapse": lambda z: np.c_[z, 0 * z], "hermite": lambda z: np.c_[z, (z * z - 1) / np.sqrt(2)],
       "hilbert": lambda z: hilbert(z, rng)}
def main():
    z = rng.standard_normal(200000); zD = rng.standard_normal(2500)
    Dv = {k: D(f(zD)) for k, f in fam.items()}
    grid = [(K, R) for K in (1, 2, 4, 8, 16, 32, 64) for R in (1.5, 2, 2.5, 3, 3.5)]
    Dosc = {kr: D(osc(*kr)(zD)) for kr in grid}
    print("D:", {k: round(v, 5) for k, v in Dv.items()}, "D(N(0,I)) sample floor", round(D(rng.standard_normal((2500, 2))), 5))
    for e in (1e-1, 1e-2, 1e-3, 1e-4):
        rho = 1 - e; zp = rho * z + np.sqrt(1 - rho ** 2) * rng.standard_normal(z.size)
        Lv = {k: L(f, z, zp) for k, f in fam.items()}; Lo = {kr: L(osc(*kr), z, zp) for kr in grid}
        for mu in (0.1, 1.0, 10.0):
            J = {k: Lv[k] + mu * Dv[k] for k in fam}
            jo = min(grid, key=lambda kr: Lo[kr] + mu * Dosc[kr]); J["osc"] = Lo[jo] + mu * Dosc[jo]
            best = min(J, key=J.get)
            print(f"1-rho {e:.0e} mu {mu:5}: " + "  ".join(f"{k} {v:.4f}" for k, v in J.items()) + f"  osc(K,R)={jo}  best {best}")

if __name__ == "__main__":
    main()
