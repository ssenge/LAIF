# c0 for the scaled family: background arc A = [pi/4 - h, pi/4] (p in [1/2 - Delta, 1/2]),
# best arm at pi/4 + h, h = arcsin(2 Delta)/2; average of the harmonic measure of A over |z - zeta| = 2h.
import numpy as np
def omega_in(rho, phi, a, b):
    t = np.linspace(a, b, 20001)
    P = (1 - rho**2) / (1 - 2 * rho * np.cos(t - phi) + rho**2)
    return np.trapezoid(P, t) / (2 * np.pi)
def omega_lb(rho, phi, a, b):                 # rigorous lower bound, Poisson >= s/(s^2+u^2)
    s = abs(1 - rho) if rho < 1 else abs(1 - 1 / rho)
    return (np.arctan((b - phi) / s) - np.arctan((a - phi) / s)) / (2 * np.pi)
worst_lb, worst_ex = 1, 1
for h in [1e-5, 1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.2, np.pi / 12]:
    a, b = np.pi / 4 - h, np.pi / 4
    zeta = np.exp(1j * (b + h))
    ts = np.linspace(0, 2 * np.pi, 3000, endpoint=False) + 1e-4
    zs = zeta + 2 * h * np.exp(1j * ts)
    lb = np.mean([omega_lb(abs(z), np.angle(z), a, b) for z in zs])
    ex = np.mean([omega_in(abs(z) if abs(z) < 1 else 1 / abs(z), np.angle(z), a, b) for z in zs[::10]])
    worst_lb, worst_ex = min(worst_lb, lb), min(worst_ex, ex)
    print(f"h={h:.3g} lb={lb:.4f} exact~{ex:.4f}")
assert worst_lb > 0.05
print("ok c0 >=", round(worst_lb, 4))
