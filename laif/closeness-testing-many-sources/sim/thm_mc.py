"""Monte Carlo of the two closeness tests exactly as specified, at the stated T and at fractions of it.  usage: thm_mc.py A|B"""
import math, sys
import numpy as np
W = sys.argv[1]; rng = np.random.default_rng(11 + (W == "B"))

def draw(p, T, mode):
    """one sample per source; the average of the p_t is exactly p (T even)"""
    U = rng.random(T); t = np.arange(T)
    v = {"iid": lambda: U, "strat": lambda: (t + U) / T, "late": lambda: (U + (t >= T // 2)) / 2,
         "two": lambda: ((t + U) / T + rng.integers(0, 2, T) / 2) % 1}[mode]()
    return np.minimum(np.searchsorted(np.cumsum(p), v, side="right"), len(p) - 1)

def test_A(p, q, mp, mq, T, eps):
    k = len(p); m = min(k, T); r = m / T
    z, z2 = draw(p, T, mp), draw(q, T, mq); a = np.bincount(z[rng.random(T) < r], minlength=k) + np.bincount(z2[rng.random(T) < r], minlength=k)
    off = np.r_[0, np.cumsum(1 + a)]; K = off[-1]
    def cnt(r, mo): x = draw(r, T, mo); return np.bincount(off[x] + (rng.random(T) * (1 + a[x])).astype(int), minlength=K)
    U = cnt(p, mp) - cnt(q, mq); V = cnt(p, mp) - cnt(q, mq)
    return float(U @ V) >= T * T * eps * eps / (2 * K)

def Lof(k, T): return max(128, math.ceil(T ** (1/3) - 1e-9), math.ceil(T / k))
def test_B(p, q, mp, mq, T, eps):
    k = len(p); L = Lof(k, T); cnt = lambda r, mo: np.bincount(draw(r, T, mo), minlength=k)
    N, N2 = cnt(p, mp), cnt(q, mq); M = cnt(p, mp) - cnt(q, mq)
    return float((M * (N - N2) * np.minimum(1, L / np.maximum(N + N2, 1))).sum()) >= 7 * math.sqrt(L * T)

def pairs(k, eps, T):
    """(name, p, q) with |p - q|_1 >= eps"""
    u = np.full(k, 1 / k); h = np.full(k, .5 / (k - 1)); h[-1] = .5; z = 1 / np.arange(1, k + 1); z /= z.sum()
    L = Lof(k, T); H = min(k // 2, int(T / (3 * L))); out = [("unif", u, 0), ("onebig", h, 1), ("zipf", z[::-1].copy(), 0)]
    if H >= 1 and k > 4: g = np.full(k, .5 / (k - H)); g[-H:] = .5 / H; out.append(("heavyblock", g, H))      # H elements with T(p+q) about 3 L
    for name, p, H in out:
        idx = np.arange((k - H) // 2 * 2); a, b = idx[::2], idx[1::2]; mv = np.minimum(p[a], p[b]); s = eps / 2 / mv.sum()
        if s > 1: continue
        q = p.copy(); q[a] += s * mv; q[b] -= s * mv
        if name == "heavyblock": q[-H:] += .25 / T; q[:(k - H) // 2 * 2] *= 1 - .25 * H / T / q[:(k - H) // 2 * 2].sum()   # small shift on the heavy part
        yield name, p, q
    if k > 2 and eps <= .8: p = np.full(k, .2 / (k - 2)); p[-2:] = .4; q = p.copy(); q[-1] += eps / 2; q[-2] -= eps / 2; yield "twobig", p, q
    p = np.zeros(k); p[:k // 2] = 2 / k; yield "disjoint", p, p[::-1].copy()
    e = np.zeros(k); e[0] = 1; yield "points", e, e[::-1].copy()

grid = {"A": ((4, 2), (64, 1), (64, .5), (256, .5), (1024, 1), (1024, .5)), "B": ((4, 2), (4, 1), (4, .25), (100, 1), (100, .5), (1000, 1), (1000, .5), (10000, 1))}[W]
print("k eps factor T R worst_equal worst_far")
for k, eps in grid:
    full = max(207 * k ** (2/3) / eps ** (4/3), 2975 * k ** .5 / eps ** 2) if W == "A" else max(692 * (k / eps ** 2) ** .75, 1910 * k ** .5 / eps ** 2)
    for fac in (.003, .01, .03, .1, 1):
        T = 2 * math.ceil(full * fac / 2); R = 60 if T > 5e4 else 300; w1 = w2 = (0, "-"); test = test_A if W == "A" else test_B
        for name, p, q in pairs(k, eps, T):
            assert abs(p.sum() - 1) < 1e-9 and abs(q.sum() - 1) < 1e-9 and q.min() >= 0 and abs(p - q).sum() >= eps - 1e-3, name
            for mp, mq in (("iid", "iid"), ("strat", "strat"), ("strat", "iid"), ("iid", "strat"), ("late", "late"), ("two", "late")):
                lab = f"{name}/{mp}/{mq}"
                for r in (p, q): w1 = max(w1, (np.mean([test(r, r, mp, mq, T, eps) for _ in range(R)]), lab))
                w2 = max(w2, (1 - np.mean([test(p, q, mp, mq, T, eps) for _ in range(R)]), lab))
        print(k, eps, fac, T, R, f"{w1[0]:.3f}({w1[1]}) {w2[0]:.3f}({w2[1]})", flush=True)
