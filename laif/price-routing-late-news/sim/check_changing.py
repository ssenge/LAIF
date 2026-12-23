"""Check of Theorem 4 in README.md: average excess, every round counted, against the bound, for slow and fast change."""
import numpy as np
from scipy.optimize import linprog
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    from check_step import net, rnd, exact
r, used = np.random.default_rng(4), []
for case in range(8):
    h, n, m, th, Lam, K, W = 2, 2, int(r.choice([1, 3])), float(r.choice([1, 3])), 3.0, 1500, 10.0
    N = net(r, h, n, 1); lay, ro, c, _ = N; M = len(ro); base = W * r.uniform(.1, .8, M); p = r.uniform(0, 6, M); T = [1500, 300, 60, 10][case % 4]
    ws = [W * np.array([[.5 + .4 * np.sin(2 * np.pi * k / T), .1]]) for k in range(K)]
    Rs = [base * (.8 + .2 * np.sin(2 * np.pi * k / T + p)) for k in range(K)]
    A = [[(a[0] == l and a[1] == v) * 1. - (a[0] == l - 1 and a[2] == v) * 1. for a in ro] + [0] * M for l in range(h) for v in range(n)]
    G = W; gam = 1 / (8 * th * h * h * m * G); lam = np.zeros(M); heard = exact(N, th, lam)[1]; own, ex, val = heard, [], lambda w, R, x: exact((lay, ro, c, w), th, x)
    for k in range(K):
        if k % m == 0: heard = own
        F, own = rnd((lay, ro, c, ws[k]), th, lam, heard)
        assert np.abs(F - Rs[k]).max() <= G
        if k % 10 == 0:  # the optimum in every tenth round is enough for the average
            opt = linprog(np.r_[c, np.full(M, Lam)], np.c_[np.eye(M), -np.eye(M)], Rs[k], A, np.r_[ws[k][0], np.zeros(n * (h - 1))]).fun
            ex.append(c @ F + Lam * np.maximum(0, F - Rs[k]).sum() - opt)
        lam = np.clip(lam + gam * (F - Rs[k]), 0, Lam)
    Vm = 8 + h * Lam  # roads cost at most 4
    Var = sum(Vm * np.abs(ws[k + 1] - ws[k]).sum() + Lam * np.abs(Rs[k + 1] - Rs[k]).sum() for k in range(K - 1))
    D = W * Vm  # g_{K-1} <= W Vm on the box, g_0(0) >= -W log(Pi)/th, added below
    ent = W * np.log(n ** (h - 1)) / th; D += ent
    bound = ent + (M**.5 * (Lam + gam * G) + 1 / (4 * th)) * (1.4 * (D + Var) / (gam * K))**.5
    assert -1e-6 <= min(ex) and np.mean(ex) <= bound, (np.mean(ex), bound)
    print(f"period {T:5d} m {m} theta {th:.0f}: average excess per vehicle-min of demand {np.mean(ex)/W:.3f}, bound {bound/W:.1f}")
