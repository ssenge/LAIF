"""The three-group tail-content statistic on two-level spectra (diagonal instances).

sigma: K heavy eigenvalues (1-mu)/K, D light eigenvalues mu/D. rho: same heavy part, light eigenvalues
mu/D (1 +- eta) on two halves, so ||rho - sigma||_1 = mu eta. Groups of m slots: rho, sigma and tau = (rho+sigma)/2.
Z = T(rho group) + T(sigma group) - 2 T(tau group), T = content of the rows of lam below row K.
Checks: under the null E Z = 0 (within 3 standard errors); under the alternative E Z lies within 25% of
C(m,2) J with J = Phi(rho) + Phi(sigma) - 2 Phi(tau) (exact, here sum of (rho_i - sigma_i)^2 / 2 over light i).
Run: python -I tail_test_demo.py   (one core, a few minutes)
"""
import bisect
import numpy as np


def rsk_shape(w):
    rows = []
    for x in w:
        for r in rows:
            i = bisect.bisect_right(r, x)
            if i == len(r):
                r.append(x); x = None; break
            r[i], x = x, r[i]
        if x is not None:
            rows.append([x])
    return [len(r) for r in rows]


def content(lam):
    return sum(l * (l - 1) / 2 - i * l for i, l in enumerate(lam))


rng = np.random.default_rng(31)


def T(p, K, m):
    return content(rsk_shape(rng.choice(len(p), size=m, p=p).tolist())[K:])


for K, D, mu, eta, m, trials in [(8, 400, 0.1, 0.6, 30000, 120), (16, 300, 0.2, 0.5, 20000, 120)]:
    sig = np.r_[np.full(K, (1 - mu) / K), np.full(D, mu / D)]
    rho = np.r_[np.full(K, (1 - mu) / K), np.full(D, mu / D) * np.r_[np.full(D // 2, 1 + eta), np.full(D - D // 2, 1 - eta)]]
    tau = (rho + sig) / 2
    J = ((rho - sig)[K:] ** 2).sum() / 2
    target = m * (m - 1) / 2 * J
    z0 = np.array([T(sig, K, m) + T(sig, K, m) - 2 * T(sig, K, m) for _ in range(trials)])
    z1 = np.array([T(rho, K, m) + T(sig, K, m) - 2 * T(tau, K, m) for _ in range(trials)])
    se0, se1 = z0.std() / np.sqrt(trials), z1.std() / np.sqrt(trials)
    assert abs(z0.mean()) <= 3 * se0, (z0.mean(), se0)
    assert abs(z1.mean() - target) <= 0.25 * target + 3 * se1, (z1.mean(), target, se1)
    print(f"K={K} D={D} mu={mu} eps={mu*eta:.3f} m={m}: null mean/se = {z0.mean()/se0:+.2f}, "
          f"alt mean / C(m,2)J = {z1.mean()/target:.3f}, alt mean / null sd = {z1.mean()/z0.std():.2f}")
print("all asserts passed")
