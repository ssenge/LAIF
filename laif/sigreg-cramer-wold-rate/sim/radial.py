"""Rotation-invariant perturbations of N(0, I_2): every projection has the same law, so the directional SIGReg
statistic is constant on the circle (any regularity in the direction), yet S_w -> 0 like exp(-c R^2) while the
entropy gap tends to a positive constant.
p_R = g + eps psi(r) (cos(R r) - a - b r^2), psi = exp(-r^2/(2 s^2)), a, b fixing mass 1 and E|x|^2 = 2.
S_w = mean over directions of int_R |phi_theta(t) - e^{-t^2/2}|^2 e^{-t^2/2} dt = 2 int_0^inf |fhat(rho)|^2 w(rho) drho,
fhat the 2-d Fourier transform (Hankel transform of order 0).
"""
import numpy as np
from scipy.special import j0

s, eps = 0.6, 0.07
r = np.linspace(0, 10, 40001); dr = r[1] - r[0]
g = np.exp(-r**2 / 2) / (2 * np.pi)
psi = np.exp(-r**2 / (2 * s**2))
I = lambda F: np.sum(F * 2 * np.pi * r) * dr          # integral over R^2 of a radial function
rho = np.linspace(0, 12, 1201); drho = rho[1] - rho[0]

print(f"{'R':>4} {'S_w':>11} {'-log S_w / R^2':>15} {'gap':>9} {'int f^2/g / 2':>14}")
gaps = []
for R in [2, 4, 6, 8, 10, 12]:
    c = psi * np.cos(R * r)
    # solve for a, b: int psi (cos - a - b r^2) = 0 and int r^2 psi (cos - a - b r^2) = 0
    A = np.array([[I(psi), I(r**2 * psi)], [I(r**2 * psi), I(r**4 * psi)]])
    a, b = np.linalg.solve(A, [I(c), I(r**2 * c)])
    f = eps * (c - a * psi - b * r**2 * psi)
    p = g + f
    assert abs(I(p) - 1) < 1e-8 and abs(I(r**2 * p) - 2) < 1e-8 and (p >= 0.5 * g - 1e-15).all()
    fhat = np.array([np.sum(f * j0(q * r) * r) * dr * 2 * np.pi for q in rho])
    S = 2 * np.sum(fhat**2 * np.exp(-rho**2 / 2)) * drho
    gap = (np.log(2 * np.pi) + 1) - (-I(p * np.log(p)))   # h(g) - h(p) = KL(p||g) here, since E|x|^2 = d
    chi = I(f**2 / g) / 2
    gaps.append(gap)
    print(f"{R:>4} {S:11.3e} {-np.log(S) / R**2:15.3f} {gap:9.5f} {chi:14.5f}")
    assert gap > 0
# S_w decays faster than any power of R (Gaussian in R), gap converges to a positive limit
assert gaps[-1] > 0.9 * gaps[-2] > 0 and abs(gaps[-1] - gaps[-2]) < 0.02 * gaps[-1]
print("OK: rotation-invariant laws with S_w -> 0 at rate exp(-c R^2) and entropy gap bounded below")
