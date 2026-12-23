"""Check of Theorem 5 in README.md: error bound, convergence with self-chosen steps, and rounds needed against the step of Theorem 1 as the network's total demand grows."""
import contextlib, io, sys
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    from check_step import net, rnd, exact
C = 1 / 5
def run(N, th, R, Lam, m, K, tuned, U0=None, check=False, goal=None):
    lay, ro, c, w = N; h, M, W = len(lay) - 1, len(ro), w.sum(); lam, U = np.zeros(M), (np.maximum(np.abs(R), 1e-3 * W) if U0 is None else U0.copy())
    heard = exact(N, th, lam)[1]; own, s, worst, ch = heard, [], 0.0, np.zeros(M, int)
    for k in range(K):
        if k % m == 0: heard = own
        F, own = rnd(N, th, lam, heard); Mx = np.maximum(F + np.maximum(0, -R), np.abs(F - R)); up = Mx > U
        if up.any(): last = k
        U = np.where(up, 2 * Mx, U); ch += up
        nU = lambda d: np.sqrt((U * d * d).sum())
        if check and k > h * m and not up.any():
            e, S = F - exact(N, th, lam)[0], sum(nU(d) for d in s[-h * m:])
            if S > 1e-12: worst = max(worst, np.sqrt((e * e / U).sum()) / (th * h * np.exp(5 * C) * S))  # dual norm
        gam = C / (th * h * h * m * U) if tuned else .25 / (th * h * h * m * W)
        new = np.clip(lam + gam * (F - R), 0, Lam); s.append(new - lam); lam = new
        if goal is not None and np.abs(F - goal).max() < 1e-2 * W / lay[0]: return k + 1
    return (F, worst, ch) if goal is None else K
r, bound = np.random.default_rng(6), 0.0
for case in range(20):
    h, m, th = int(r.integers(2, 5)), int(r.choice([1, 3])), float(r.choice([.3, 1, 3]))
    N = net(r, h, 2, int(r.integers(1, 3))); M, W = len(N[1]), N[3].sum(); R = W * r.uniform(-.1, .6, M)
    F, b, ch = run(N, th, R, 4.0, m, 150, True, U0=W * 10.0 ** r.uniform(-3, 0, M), check=True); bound = max(bound, b)
    assert ch.max() <= 1 + np.log2(1.7e3)
assert bound <= 1
print("largest |e| / bound:", round(bound, 3))
for q in (1, 4, 16):  # q copies of one district side by side: same roads and local flows, total demand q times as large
    r = np.random.default_rng(2); N0 = net(r, 2, 2, 1); lay, ro, c, w = N0; W = w.sum(); R = W * r.uniform(.15, .6, len(ro))
    goal = run(N0, 1.0, R, 3.0, 1, 20000, True)[0]
    a = run(N0, 1.0, R, 3.0, 1, 40000, True, goal=goal)
    # the copies do not interact; only the step of Theorem 1 depends on the total demand q W
    lam, k = np.zeros(len(ro)), 0; H = [lam] * 2
    while k < 40000:
        F = rnd(N0, 1.0, H[0], exact(N0, 1.0, H[1])[1])[0]; k += 1
        if np.abs(F - goal).max() < 1e-2 * W / 2: break
        H = [np.clip(H[0] + .25 / (4 * q * W) * (F - R), 0, 3.0), H[0]]
    print(f"{q:3d} districts: rounds to 1% with own steps {a}, with the step from total demand {k}")
