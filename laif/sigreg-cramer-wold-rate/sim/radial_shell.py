"""Rotation-invariant perturbations of N(0, I_2) with fhat concentrated on the circle |xi| = R:
f = eps psi(r) J0(R r) (J0(R|x|) is the Fourier transform of the uniform measure on that circle, so fhat is that
measure smoothed at scale 1/s), with mass and second-moment corrections; |J0| <= 1 and psi <= e^{-r^2/2} give |f| <= g/2. S_w decays like exp(-c R^2) and the entropy gap like 1/R, so
gap ~ (log 1/S_w)^{-1/2}: a logarithmic rate with directional regularity of every order.
2-d radial transforms: fhat(rho) = 2 pi int f(r) J0(rho r) r dr, f(r) = (1/2 pi) int fhat(rho) J0(rho r) rho drho.
"""
import numpy as np
from scipy.special import j0

s = 0.6
r = np.linspace(0, 9, 18001); dr = r[1] - r[0]
g = np.exp(-r**2 / 2) / (2 * np.pi)
psi = np.exp(-r**2 / (2 * s**2))
I = lambda F: np.sum(F * 2 * np.pi * r) * dr

rows = []
print(f"{'R':>4} {'eps':>9} {'S_w':>11} {'-log S/R^2':>11} {'gap':>10} {'gap*sqrt(log 1/S)':>18}")
for R in [3, 5, 7, 9, 11, 13, 15]:
    shell = psi * j0(R * r)
    A = np.array([[I(psi), I(r**2 * psi)], [I(r**2 * psi), I(r**4 * psi)]])
    a, b = np.linalg.solve(A, [I(shell), I(r**2 * shell)])
    unit = shell - a * psi - b * r**2 * psi                        # mass 0, second moment 0
    eps = 0.45 / (2 * np.pi) / (1 + abs(a) + abs(b) * 4 * s**2)   # |f| <= g/2 (r^2 psi <= 2 s^2 e^-1 psi... bound)
    f = eps * unit; p = g + f
    assert abs(I(f)) < 1e-9 and abs(I(r**2 * f)) < 1e-8 and (p >= 0.5 * g - 1e-15).all()
    rho = np.linspace(0, R + 12, 1601); drho = rho[1] - rho[0]
    fhat = np.array([np.sum(f * j0(x * r) * r) * dr * 2 * np.pi for x in rho])
    S = 2 * np.sum(fhat**2 * np.exp(-rho**2 / 2)) * drho
    gap = (np.log(2 * np.pi) + 1) + I(p * np.log(p))            # = KL(p||g) since E|x|^2 = d
    rows.append((R, S, gap))
    print(f"{R:>4} {eps:9.2e} {S:11.3e} {-np.log(S) / R**2:11.3f} {gap:10.3e} {gap * np.sqrt(np.log(1 / S)):18.4f}")
R_, S_, G_ = map(np.array, zip(*rows))
# S decays like exp(-c R^2): -log S / R^2 settles; the gap is not polynomial in S: gap / S^k blows up for any k > 0
big = (R_ >= 7) & (S_ > 1e-17)                                  # small R: corrections dominate; S < 1e-17: quadrature floor
assert (np.diff(np.log(S_[big])) < 0).all() and (G_ > 0).all()
k = np.polyfit(np.log(np.log(1 / S_[big])), np.log(G_[big]), 1)[0]
print(f"fitted gap ~ (log 1/S)^{k:.2f}")
assert -0.8 < k < -0.3   # predicted -(d-1)/2 = -0.5
print("OK: smooth rotation-invariant family, gap decays only logarithmically in S_w")
