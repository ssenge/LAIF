"""Checks for README.md: bound (2), Theorem 1 at the step 1/4 with background traffic and message interval m, thresholds of Theorems 2 and 3."""
import numpy as np
from scipy.optimize import linprog

def net(r, h, n, nb):
    """h layers of n nodes, then the nb destinations: roads (layer, tail, head); commodity b may use all roads but ends at its own node."""
    lay = [n] * h + [nb]
    ro = [(l, i, j) for l in range(h) for i in range(lay[l]) for j in range(lay[l + 1])]
    return lay, np.array(ro), r.uniform(1, 4, len(ro)), r.uniform(0, 1, (nb, n)) * r.integers(1, 9)

def rnd(N, th, lam, heard):
    """One round: heard[b][l]: values of layer l that layer l-1 uses. Returns flow and own values."""
    lay, ro, c, w = N; h, F, own = len(lay) - 1, np.zeros(len(ro)), []
    for b in range(lay[-1]):
        f, V = w[b], [None] * (h + 1)
        V[h] = np.where(np.arange(lay[h]) == b, 0.0, np.inf)
        for l in range(h):
            m = ro[:, 0] == l
            x = (c[m] + lam[m]).reshape(lay[l], lay[l + 1]) + (V[h] if l + 1 == h else heard[b][l + 1])
            lo = x.min(1, keepdims=True); e = np.exp(-th * (x - lo)); V[l] = lo[:, 0] - np.log(e.sum(1)) / th
            y = f[:, None] * e / e.sum(1, keepdims=True); F[m] += y.ravel(); f = y.sum(0)
        own.append(V)
    return F, own
def exact(N, th, lam):
    v = [[None] * len(N[0])] * N[0][-1]
    for l in range(len(N[0]) - 2, -1, -1):  # values from the back: repeat rounds until they reach the origin
        v = rnd(N, th, lam, [[np.zeros(n) if q is None else q for n, q in zip(N[0], u)] for u in v])[1]
    return rnd(N, th, lam, v)
def run(N, th, R, Lam, gam, m, K, check):
    M = len(N[1]); lam = np.zeros(M); heard = exact(N, th, lam)[1]; own, s, worst = heard, [], 0.0
    h, W = len(N[0]) - 1, N[3].sum(); L, x = th * h * W, gam * th * W * h * h * m
    for k in range(K):
        if k % m == 0: heard = own
        F, own = rnd(N, th, lam, heard)
        S = sum(s[-h * m:])
        if check and S > 1e-12: worst = max(worst, np.linalg.norm(F - exact(N, th, lam)[0]) / (L * np.exp(4 * x) * S))
        new = np.clip(lam + gam * (F - R), 0, Lam); s.append(np.linalg.norm(new - lam)); lam = new
    return F, s[-1], worst
r, bound, gap = np.random.default_rng(3), 0.0, -9.0
for case in range(24):
    h, n, m, th = int(r.integers(2, 5)), 2, int(r.choice([1, 3, 6])), float(r.choice([.3, 1]))
    N = net(r, h, n, 1); W, M = N[3].sum(), len(N[1]); R = W * r.uniform(-.1, .7, M)
    bound = max(bound, run(N, th, R, 4.0, .25 / (th * W * h * h * m), m, 120, True)[2])
for case in range(5):  # convergence: h = 2
    th, m = 1.0, int(r.choice([2, 5])); N = net(r, 2, 2, 1); lay, ro, c, w = N; W, M = w.sum(), len(ro); R, Lam = W * r.uniform(-.1, .6, M), 3.0
    F, last, _ = run(N, th, R, Lam, .25 / (th * W * 4 * m), m, 30000, False)
    A = [[(a[0] == l and a[1] == v) * 1. - (a[0] == l - 1 and a[2] == v) * 1. for a in ro] + [0] * M for l in range(2) for v in range(2)]
    lp = linprog(np.r_[c, np.full(M, Lam)], np.c_[np.eye(M), -np.eye(M)], R, A, np.r_[w[0], 0, 0])
    assert lp.status == 0 and last < 1e-4, (lp.status, last)  # prices that tend to zero do so slowly
    gap = max(gap, (c @ F + Lam * np.maximum(0, F - R).sum() - lp.fun) / W - np.log(2) / th)
assert bound <= 1 and gap <= 0, (bound, gap)
for m in (3, 5, 9, 20):
    rad = lambda kap: np.abs(np.roots([1, -(1 - kap * (m - 1)), kap])).max()
    assert rad(1.01 * max(2 / (m - 2), 0)) > 1 and (m < 5 or rad(.99 * 2 / (m - 2)) < 1), m
print("largest |e| / bound (2):", round(bound, 4), "| cost gap minus log(Pi)/th (must be <= 0):", round(gap, 4))

# Theorem 2
def radius(h, kap):  # y(k+1) = y(k) - kap sum_{j<h} y(k-j); z^h - z^(h-1) + kap (z^(h-1) + ... + 1)
    p = np.zeros(h + 1); p[0], p[1] = 1, -1; p[1:] += kap
    return np.abs(np.roots(p)).max()
def swing(h, kap, th=3.0, W=20.0, D=2.0, n=6000):
    gam, lam = 4 * kap / (th * W), np.full((h, h), D / h)  # lam[j]: prices j rounds ago
    lam[:, 0] += 1e-3
    out = []
    for k in range(n):
        x = sum(lam[j, j] for j in range(h)) - D  # A minus B
        f = W / (1 + np.exp(th * x)); out.append(f)
        lam = np.vstack([np.maximum(0, lam[0] + gam * (f - W / 2)), lam[:-1]])
    return np.ptp(out[-500:]) / W
for h in (1, 2, 3, 5, 8, 12):
    k = 2 * np.sin(np.pi / (2 * h)) ** 2
    lo, hi = radius(h, .99 * k), radius(h, 1.01 * k)
    assert lo < 1 - 1e-6 and hi > 1 + 1e-6, (h, lo, hi)
    assert all(radius(h, c * k) > 1 for c in (1.5, 3, 10, 100))
    a, b = swing(h, .8 * k), swing(h, 1.2 * k)
    assert a < 1e-3 < .02 < b, (h, a, b)
    print("h", h, "threshold gam th W =", round(4 * k, 3), "x h^2 =", round(4 * k * h * h, 2), "| swing below/above:", f"{a:.1e} {b:.2f}")
