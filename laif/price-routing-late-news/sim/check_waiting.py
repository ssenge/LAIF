"""Check of the Corollary in README.md: price = expected waiting time (g = 1). (i) convergence at th h kap tau = 1/5 on random networks, (iii) the two-route network around th h^2 T = 4 h^2 sin^2(pi/(2h)) <= pi^2."""
import contextlib, io
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    from check_step import net, rnd, exact
r = np.random.default_rng(11)
for case in range(8):
    h, m = int(r.integers(2, 4)), int(r.choice([1, 2])); N = net(r, h, 2, 1); M, W = len(N[1]), N[3].sum()
    C = W * r.uniform(.45, 1.2, M); B = r.uniform(0, .3, M) * C; kap, T = max(1, ((W + B) / C).max()), 1.0  # C stands for rho C
    th = 1 / (5 * h * kap * h * m * T); lam = np.zeros(M); heard = own = exact(N, th, lam)[1]; seen, tail = 0.0, []
    K = 20000
    for k in range(K):
        if k % m == 0: heard = own
        F, own = rnd(N, th, lam, heard); seen = max(seen, (np.maximum(F + B, np.abs(F + B - C)) / C).max())
        lam = np.clip(lam + T * ((F + B) / C - 1), 0, 200.0)
        if k >= K - 200: tail.append(F)
    assert seen <= kap + 1e-9; sw = np.ptp(np.array(tail), axis=0).max() / W
    over = (F + B - C).max() / W; priced = int(((lam > 1e-6) & (lam < 199)).sum())
    print(f"h {h} m {m} kap {kap:.2f} th {th:.4f}: flow moves {sw:.1e} of the demand in the last 200 rounds, largest overload {over:+.4f}, roads with a price {priced}")
    assert sw < 1e-3
def swing(h, th, K=8000):  # Theorem 2: route A of h roads with rho C = W/2, route B never priced and longer by D; the origin hears of road j after j rounds
    W, D, lam, H = 1.0, 3.0, np.full(h, 3.0 / h * 1.001), []
    for k in range(K):
        H.append(lam.copy()); z = sum(H[max(0, k - j)][j] for j in range(h)); x = W / (1 + np.exp(np.clip(th * (z - D), -500, 500)))
        lam = np.clip(lam + x / (W / 2) - 1, 0, 100 * D); H[-1] = np.append(H[-1], x)
    return np.ptp([a[-1] for a in H[-400:]])
for h in (2, 3, 5, 8):
    s = 4 * np.sin(np.pi / (2 * h)) ** 2  # threshold of th T, T = 1
    a = [swing(h, f * s) for f in (.8, .95, 1.05, 1.2)]
    print(f"h {h}: threshold of th h tau {h * h * s:.2f}; swing of the flow at 0.8, 0.95, 1.05, 1.2 of it", np.round(a, 4))
    assert max(a[:2]) < 1e-3 and min(a[2:]) > .05
