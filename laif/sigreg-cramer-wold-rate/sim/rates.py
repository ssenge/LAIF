"""Part D: averaged SIGReg statistic S_w = int |f^|^2 W vs L2 distance, d = 2.
f = eps * psi_s(x) sin(R x_1), psi_s = N(0, s^2 I) density.  W(xi) = w(|xi|) / (2 pi |xi|) in d = 2.
Checks (1) the splitting bound ||f||^2 <= (2pi)^-2 [2pi R0 S_w / wmin(R0) + int_{|xi|>R0} |f^|^2] for every R0,
(2) Gaussian w: log(1/S_w) grows like c R^2 (log rate); polynomial w: S_w ~ R^-(2a+1) (polynomial rate)."""
import numpy as np

s, eps, beta = 0.6, 1.0, 1.0
r = np.linspace(1e-6, 60, 6001); ph = np.linspace(0, 2 * np.pi, 721)[:-1]
dr, dph = r[1] - r[0], ph[1] - ph[0]
RR, PP = np.meshgrid(r, ph, indexing="ij"); X, Y = RR * np.cos(PP), RR * np.sin(PP)

def fhat2(R):  # |f^(xi)|^2, f^ = eps/(2i) (psi^(xi - R e1) - psi^(xi + R e1)), psi^(xi) = exp(-s^2 |xi|^2 / 2)
    a = np.exp(-s**2 * ((X - R)**2 + Y**2) / 2) - np.exp(-s**2 * ((X + R)**2 + Y**2) / 2)
    return (eps / 2 * a)**2

ws = {"gauss": lambda t: np.exp(-t**2 / 2), "poly a=1": lambda t: (1 + t**2)**-1.0}
for name, w in ws.items():
    out = []
    for R in [2, 4, 6, 8, 10]:
        F = fhat2(R)
        S = (F * w(RR) / (2 * np.pi)).sum() * dr * dph            # polar: dxi = r dr dph, W = w/(2 pi r)
        L2 = (F * RR).sum() * dr * dph / (2 * np.pi)**2
        H = (F * (1 + RR**2)**beta * RR).sum() * dr * dph / (2 * np.pi)**2
        for R0 in [1, 3, 5, 9, 15]:                               # splitting bound, wmin = min_{t<=R0} w = w(R0)
            tail = (F * RR)[r > R0].sum() * dr * dph / (2 * np.pi)**2
            assert L2 <= 2 * np.pi * R0 * S / w(R0) / (2 * np.pi)**2 + tail + 1e-12
        out.append((R, S, L2, H))
        print(f"{name:9s} R={R:2d} S_w={S:.3e} L2^2={L2:.4f} H^2/L2^2={H / L2:6.1f}")
    Rs = np.array([o[0] for o in out]); Ss = np.array([o[1] for o in out])
    if name == "gauss":
        c = np.polyfit(Rs[2:]**2, -np.log(Ss[2:]), 1)[0]
        print(f"  -log S_w ~ {c:.3f} R^2 (theory s^2/(2s^2+1) = {s**2 / (2 * s**2 + 1):.3f})")
        assert abs(c - s**2 / (2 * s**2 + 1)) < 0.02
    else:
        p = np.polyfit(np.log(Rs[2:]), np.log(Ss[2:]), 1)[0]
        print(f"  S_w ~ R^{p:.2f} (theory -(2a + d - 1) = -3)")
        assert abs(p + 3) < 0.3
print("ok")
