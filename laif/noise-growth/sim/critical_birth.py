"""Critical birth rate of the linearized LPA model with noise s*(xi_l, xi_p, xi_a), entries +-1, independent in time.
Compares the zero of the growth rate in b with b0*(1 - s^2/(2(1+2 mu_a)) * (mu_a E(l-p)^2 + E(l-a)^2 + E(p-a)^2)).
Usage: critical_birth.py <output folder>."""
import sys
import numpy as np
mul, mua = 0.2, 0.5
b0 = mua/(1 - mul)
R, T, BURN = 4000, 1500, 60
def noise(kind, rng):
    e = rng.integers(0, 2, (3, T, R))*2.0 - 1
    if kind == "independent": return e
    if kind == "adult": return np.stack([0*e[0], 0*e[0], e[2]])       # noise on adults only
    if kind == "recruitment": return np.stack([e[0], 0*e[0], 0*e[0]])  # noise on larval recruitment only
    if kind == "common": return np.stack([e[0]]*3)
def growth(b, s, z):
    """(1/T) log growth; the noise sum of the common factor, which has mean zero, is subtracted to reduce variance"""
    w = np.array([mua, mua, 1])/(1 + 2*mua)
    L, P, A = (np.full(R, x) for x in (b, mua, 1.0)); tot = np.zeros(R)
    f = np.exp(s*z)
    for t in range(T):
        L, P, A = b*f[0, t]*A, (1 - mul)*f[1, t]*L, f[2, t]*(P + (1 - mua)*A)
        n = L + P + A; L, P, A = L/n, P/n, A/n
        if t >= BURN: tot += np.log(n) - s*np.tensordot(w, z[:, t], 1)
    g = tot/(T - BURN)
    return g.mean(), g.std()/np.sqrt(R)
D = {"independent": (2, 2, 2), "adult": (0, 1, 1), "recruitment": (1, 1, 0), "common": (0, 0, 0)}
def formula(kind, s): lp, la, pa = D[kind]; return 1 - s*s/(2*(1 + 2*mua))*(mua*lp + la + pa)
def crit(kind, s, z):
    lo, hi = 0.3*b0, 1.2*b0; glo, ghi = growth(lo, s, z)[0], growth(hi, s, z)[0]
    assert glo < 0 < ghi
    for _ in range(7):                                             # secant steps on log b, kept inside the bracket
        x = np.exp(np.log(lo) + (np.log(hi) - np.log(lo))*(-glo)/(ghi - glo)); g, se = growth(x, s, z)
        if abs(g) < 1e-7: break
        if g < 0: lo, glo = x, g
        else: hi, ghi = x, g
    return x/b0, se
kind = sys.argv[2]
rng = np.random.default_rng(5); z = noise(kind, rng); rows = []
for s in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6):
    r, se = crit(kind, s, z); rows.append((s, r, formula(kind, s))); print(f"{kind} s={s}: b_c/b0 = {r:.5f}, formula {formula(kind, s):.5f}, s.e. of growth {se:.1e}")
    if kind == "common": assert abs(r - 1) < 2e-3
    else: assert r < 1 and abs(r - formula(kind, s)) < 2.5*s**4*D[kind][1]/1 + 2e-3
np.savetxt(f"{sys.argv[1]}/crit_{kind}.csv", rows, header="s sim formula", comments="", fmt="%.6f")
