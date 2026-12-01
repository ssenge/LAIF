"""Continuum calibration check (floating point) for the box control problem
  |p'| <= F, |s'| <= F,  F(p, s) = 2 sqrt(1 - p^2 - (K-1) s^2),  start (1, 0), target s >= p,
which is the large-N limit of the symmetric BSS program. Candidate W = min(D, H):
  D(p,s) = time of the diagonal move (p down, s up) to the meeting point, D_p - D_s = 1/F;
  H(p,s) = anti-diagonal move to (p-s, 0), then the GRK path from there, H_p + H_s = 1/F.
W is a calibration iff |W_p| + |W_s| <= 1/F a.e.; then every path needs time >= W(1,0) = tau_GRK.
usage: calib.py K [grid]"""
import sys, numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from scan import c_grk

K = int(sys.argv[1]); n = int(sys.argv[2]) if len(sys.argv) > 2 else 40
iF = lambda p, s: 1 / (2 * np.sqrt(max(1 - p * p - (K - 1) * s * s, 1e-300)))
def D(p, s):
    sg = p + s
    if 1 - (sg / 2) ** 2 * K <= 0: return np.inf
    return quad(lambda x: iF(x, sg - x), sg / 2, p, limit=200, epsabs=1e-13, epsrel=1e-12)[0]
def H0(x):
    if x <= 0: return 0.0
    f = lambda x1: (np.arccos(x1) - np.arccos(x)) / 2 + D(x1, 0)
    r = minimize_scalar(f, bounds=(1e-12, min(x, 2 / np.sqrt(K) * (1 - 1e-12))), method="bounded", options={"xatol": 1e-12})
    return min(r.fun, f(x))
def H(p, s):
    return H0(p - s) + quad(lambda r: iF(p - s + r, r), 0, s, limit=200, epsabs=1e-13, epsrel=1e-12)[0]
def A(p, s, r):   # anti-diagonal move (p and s down) from (p, s) to (p - r, s - r)
    return quad(lambda u: iF(p - r + u, s - r + u), 0, r, limit=200, epsabs=1e-13, epsrel=1e-12)[0]
def G(p, s):   # anti-diagonal for r, then diagonal to the target
    f = lambda r: A(p, s, r) + D(p - r, s - r)
    if s <= 0: return f(0.0)
    rr = minimize_scalar(f, bounds=(0, s), method="bounded", options={"xatol": 1e-12})
    return min(rr.fun, f(0.0), f(s))
W = lambda p, s: min(G(p, s), H(p, s))

tau = np.pi / 4 - c_grk(K) / np.sqrt(K)
assert abs(W(1.0, 0.0) - tau) < 1e-8, (W(1.0, 0.0), tau)
h = 1e-6; worst = -np.inf
for p in np.linspace(0.02, 0.999, n):
    for s in np.linspace(0, p, n, endpoint=False)[1:]:
        if 1 - p * p - (K - 1) * s * s < 1e-3: continue
        d, hh = G(p, s), H(p, s)
        if not np.isfinite(min(d, hh)) or abs(d - hh) < 1e-5: continue   # skip the kink line
        f = G if d < hh else H
        gp = (f(p + h, s) - f(p - h, s)) / (2 * h); gs = (f(p, s + h) - f(p, s - h)) / (2 * h)
        v = (abs(gp) + abs(gs)) / iF(p, s) - 1; worst = max(worst, v)
        if v > 1e-5 and "-v" in sys.argv: print(f"p={p:.3f} s={s:.3f} piece={'D' if d < hh else 'H'} Wp*F={gp/iF(p,s):+.3f} Ws*F={gs/iF(p,s):+.3f}")
print(f"K={K} W(1,0)={W(1.0, 0.0):.10f} tau_GRK={tau:.10f} max (|W_p|+|W_s|)F - 1 = {worst:.2e}")
assert worst < 1e-5
