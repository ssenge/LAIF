# Idealized simulation of the static-grid r-round algorithm on the spherical cap (Theorem 8).
# theta within 20 degrees of e1, 3/8 <= |theta| <= 5/8; actions x = cos(a) g + sin(a) e_i (and g) stay in the cap.
# Each mean is estimated within precision delta, with errors of random sign at full size delta; in a third of the
# runs one estimate per round fails and takes an arbitrary value in [0, 1]. After each round the direction estimate is
# projected onto the cone of angle 20 degrees around e1. Calls per action: L/delta. Asserts regret <= 40 r (D L)^{(2r-2)/(2r-1)} T^{1/(2r-1)}
# and that every action lies in the cap.
import numpy as np
rng = np.random.default_rng(7)
COS30 = np.sqrt(3) / 2
COS20, SIN20 = np.cos(np.radians(20)), np.sin(np.radians(20))

def project(v):
    if v[0] >= COS20: return v
    u = v.copy(); u[0] = 0
    if np.linalg.norm(u) == 0: u[1] = 1.0
    u /= np.linalg.norm(u); w = np.zeros(len(v)); w[0] = COS20
    return w + SIN20 * u

def run(theta, T, r, d, fail):
    D = d ** 1.5; L = np.log(4 * d * T * r)
    q = (T / (D * L)) ** (1 / (2 * r - 1))
    nrm = np.linalg.norm(theta); g = theta / nrm
    gh = np.zeros(d); gh[0] = 1.0; eta_prev = 0.35
    used = 0; regret = 0.0
    for j in range(1, r):
        eta = 0.35 * q ** (-j); a = min(0.08, eta_prev)
        eps = eta / (6 * np.sqrt(d)); delta = a * eps
        n_act = int(np.ceil(L / delta))                     # calls per action
        Q, _ = np.linalg.qr(np.column_stack([gh, rng.normal(size=(d, d - 1))]))
        E = Q[:, 1:] * np.sign(Q[:, :1].T @ gh)             # orthonormal basis of gh-perp
        acts = [gh] + [np.cos(a) * gh + s * np.sin(a) * E[:, i] for i in range(d - 1) for s in (1, -1)]
        for x in acts:
            assert x[0] >= COS30 - 1e-12, (j, x[0])
            regret += n_act * (nrm - x @ theta)
        used += n_act * len(acts)
        mu = np.array([x @ theta for x in acts]) + delta * rng.choice([-1.0, 1.0], len(acts))
        if fail: mu[rng.integers(len(acts))] = rng.uniform(0, 1)
        b0 = mu[0]; b = (mu[1::2] - mu[2::2]) / (2 * np.sin(a))
        th = b0 * gh + E @ b
        gh_new = project(th / np.linalg.norm(th)) if np.linalg.norm(th) > 0 else gh
        if not fail: assert np.linalg.norm(gh_new - g) <= eta + 1e-12, (j, np.linalg.norm(gh_new - g), eta)
        gh = gh_new; eta_prev = eta
    assert used <= T, (used, T)
    regret += (T - used) * (nrm - gh @ theta)               # last round: exploit
    return regret, D, L

worst = 0
for trial in range(400):
    d = int(rng.integers(2, 25)); r = int(rng.integers(2, 6))
    T = float(10 ** rng.uniform(8, 16))
    D = d ** 1.5; L = np.log(4 * d * T * r)
    if (T / (D * L)) ** (1 / (2 * r - 1)) < 25: continue     # theorem range T >= D L C^{2r-1}, C = 25 (round 1 costs about 430 D L q calls)
    u = rng.normal(size=d); u[0] = 0; u /= np.linalg.norm(u)
    ang = np.radians(rng.uniform(0, 20)); nrm = rng.uniform(3 / 8, 5 / 8)
    e1 = np.zeros(d); e1[0] = 1
    theta = nrm * (np.cos(ang) * e1 + np.sin(ang) * u)
    fail = trial % 3 == 0
    R, D, L = run(theta, T, r, d, fail)
    if fail: continue                                       # failure runs test only the cap invariant
    bound = 40 * r * (D * L) ** ((2 * r - 2) / (2 * r - 1)) * T ** (1 / (2 * r - 1))
    worst = max(worst, R / bound)
    assert R <= bound, (d, r, T, R, bound)
print("ok worst ratio", round(worst, 3))
