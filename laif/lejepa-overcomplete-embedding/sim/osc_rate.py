"""Exploratory: best oscillating encoder (z, g_{K,R}(z)) for J = L + mu D, N = 1, M = 2, against the best linear
encoder s (z, 0); fitted exponent of the oscillating optimum in 1 - rho at fixed mu, and the crossover."""
import numpy as np, sys
sys.path.insert(0, "sim"); from finite_weight import D, osc
rng = np.random.default_rng(2); z = rng.standard_normal(200000); zD = rng.standard_normal(2500)
g = lambda v: 1 / np.sqrt(1 + 2 * v) - 2 / np.sqrt(2 + v) + 1 / np.sqrt(3)
t = (np.arange(2000) + 0.5) * np.pi / 2000; Dlin = lambda s: np.mean(g(s * s * np.cos(t) ** 2))
grid = [(K, R) for K in (1, 2, 3, 4, 6, 8, 12, 16) for R in (1.5, 2, 2.5, 3, 3.5)]
Dg = {kr: D(osc(*kr)(zD)) for kr in grid}
for mu in (0.1, 1.0):
    es, Js = [], []
    for e in (3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5):
        rho = 1 - e; zp = rho * z + np.sqrt(1 - rho ** 2) * rng.standard_normal(z.size)
        Jo = min(np.mean(np.sum((osc(*kr)(zp) - osc(*kr)(z)) ** 2, 1)) + mu * Dg[kr] for kr in grid)
        Jl = min(2 * s * s * e + mu * Dlin(s) for s in np.linspace(0, 2, 401))
        es.append(e); Js.append(Jo); print(f"mu {mu} 1-rho {e:.0e}: osc {Jo:.4f}  linear {Jl:.4f}  -> {'osc' if Jo < Jl else 'linear'}")
    print("   fitted exponent of osc optimum in (1-rho), last 4 points:", np.polyfit(np.log(es[-4:]), np.log(Js[-4:]), 1)[0].round(3))
