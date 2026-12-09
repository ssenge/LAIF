# Average of the harmonic measure of the arc A=[pi/6,pi/4] (in C minus the unit circle)
# over the circle |z - zeta| = 2h, zeta = e^{i(pi/4 + h)}; exact Poisson closed form,
# and the rigorous half-plane lower bound used in the notes (Poisson >= s/(s^2+u^2)).
import numpy as np
a, b = np.pi / 6, np.pi / 4
def omega_in(rho, phi):                      # exact harmonic measure in the disk
    k = (1 + rho) / (1 - rho)
    F = lambda t: np.arctan(k * np.tan((t - phi) / 2))
    # integrate Poisson kernel numerically (robust to branch issues)
    t = np.linspace(a, b, 4001)
    P = (1 - rho**2) / (1 - 2 * rho * np.cos(t - phi) + rho**2)
    return np.trapezoid(P, t) / (2 * np.pi)
def omega(z):
    rho, phi = abs(z), np.angle(z)
    return omega_in(rho, phi) if rho < 1 else omega_in(1 / rho, phi)
def omega_lb(z):                              # half-plane lower bound, inside or outside
    rho, phi = abs(z), np.angle(z)
    s = abs(1 - rho) if rho < 1 else abs(1 - 1 / rho)
    return (np.arctan((b - phi) / s) - np.arctan((a - phi) / s)) / (2 * np.pi)
worst_exact, worst_lb = 1, 1
for h in [1e-4, 1e-3, 1e-2, 0.03, 0.1, 0.2, np.pi / 12]:
    zeta = np.exp(1j * (b + h))
    ts = np.linspace(0, 2 * np.pi, 2000, endpoint=False) + 1e-3
    zs = zeta + 2 * h * np.exp(1j * ts)
    ex = np.mean([omega(z) for z in zs]); lb = np.mean([omega_lb(z) for z in zs])
    assert lb <= ex + 1e-6, (h, lb, ex)
    worst_exact, worst_lb = min(worst_exact, ex), min(worst_lb, lb)
    print(f"h={h:.4g} avg_omega={ex:.4f} half-plane_lb={lb:.4f}")
assert worst_lb > 0.05, worst_lb
print("ok c0 >=", round(worst_lb, 4))
