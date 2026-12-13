"""Checks for hierarchical old information (two links, k routers in a regular hierarchy, one rate increase).

Level l blocks have size c_l (c_0 = 1, c_l divides c_{l+1}, c_h = k), g_l = k / c_l blocks.
Router j knows the inflows and decisions of its level-l block Delta_l late (0 = Delta_0 < ... < Delta_h);
on phase l = [Delta_l, Delta_{l+1}) the link-1 inflow of a level-l block depends only on S restricted to it.
Price: delta * A with A = s * sum_l (1 - 1/g_l)(Delta_{l+1} - Delta_l), up to a term of order sqrt(Delta).
"""
import itertools, math, random
from price_check import loss

def lstar(A, c, nu1, delta):
    if c == 0:
        return delta * A
    V = -nu1 * delta * c + math.sqrt((nu1 * delta * c) ** 2 + 2 * nu1 * delta * A)
    return V * V / (2 * nu1)

def check(sizes, seed, trials=40, n=40):
    rnd = random.Random(seed)
    k, h = sizes[-1], len(sizes) - 1
    for _ in range(trials):
        nu1 = rnd.uniform(1, 3); s = rnd.uniform(0.1, 0.9) * nu1; beta = s * rnd.uniform(1, 2)
        delta = rnd.uniform(0.05, 1)
        D = [0.0] + sorted(rnd.uniform(0.3, 4) for _ in range(h))
        L = [D[l + 1] - D[l] for l in range(h)]
        g = [k // sizes[l] for l in range(h)]
        A = s * sum((1 - 1 / g[l]) * L[l] for l in range(h))
        c = sum(1 / g[l] for l in range(h) if g[l] >= 2)
        Ls = lstar(A, c, nu1, delta)
        assert Ls >= delta * A - delta * c * math.sqrt(2 * nu1 * delta * A) - 1e-9 and Ls <= delta * A + 1e-12
        base = (nu1 - s) / k
        prof = {}
        def block_profile(l, B, T):
            key = (l, B, T)
            if key not in prof:
                top = base * sizes[l] + len(T) * beta
                prof[key] = [rnd.uniform(0, top) if rnd.random() < 0.6 else top for _ in range(n)]
            return prof[key]
        worst, share_worst = 0.0, 0.0
        for r in range(1, k + 1):
            for S in itertools.combinations(range(k), r):
                S = frozenset(S)
                window, share = [], []
                for l in range(h):
                    dt = L[l] / n
                    hit = 0
                    rows = []
                    for B in range(g[l]):
                        T = frozenset(j for j in S if j // sizes[l] == B)
                        hit += bool(T)
                        rows.append(block_profile(l, B, T))
                    window += [(sum(row[i] for row in rows), dt) for i in range(n)]
                    share += [(nu1 - s + hit * s / g[l], dt) for _ in range(n)]
                worst = max(worst, loss_var(window, nu1, s, r * beta, delta))
                ls = loss_var(share, nu1, s, r * beta, delta)
                exact = delta * s * sum((1 - sum(1 for B in range(g[l]) if any(j // sizes[l] == B for j in S)) / g[l]) * L[l]
                                        for l in range(h))
                assert abs(ls - exact) < 1e-6, (ls, exact)
                share_worst = max(share_worst, ls)
        assert worst >= Ls - 1e-6, (worst, Ls)
        assert abs(share_worst - delta * A) < 1e-6
    print("ok", sizes, trials)

def loss_var(window, nu1, s, beta_total, delta):
    """loss of price_check with steps of varying length: rescale each step to unit length is not valid,
    so integrate directly with the same completion."""
    opt_rate = min(nu1 - s + beta_total, nu1)
    q, area, deficit = 0.0, 0.0, 0.0
    for f, dt in window:
        q_new = max(q + (f - nu1) * dt, 0.0)
        if q > 0 or q_new > 0:
            # exact area of a piecewise linear queue that may hit zero inside the step
            if q_new > 0:
                area += (q + q_new) / 2 * dt
            else:
                area += q * q / (2 * (nu1 - f))
        deficit += (opt_rate - f) * dt
        q = q_new
    area += q * q / (2 * nu1)
    deficit += q
    return delta * max(deficit, 0.0) + area

def check_near_share(sizes, seed, trials=60, n=40):
    """Share rule with extra eps_l per hit block on phase l (over-sharing builds a queue in coarse worlds)."""
    rnd = random.Random(seed)
    k, h = sizes[-1], len(sizes) - 1
    best = float("inf")
    for _ in range(trials):
        nu1 = rnd.uniform(1, 3); s = rnd.uniform(0.1, 0.9) * nu1; beta = s * rnd.uniform(1, 2)
        delta = rnd.uniform(0.05, 1)
        D = [0.0] + sorted(rnd.uniform(0.3, 4) for _ in range(h))
        L = [D[l + 1] - D[l] for l in range(h)]
        g = [k // sizes[l] for l in range(h)]
        A = s * sum((1 - 1 / g[l]) * L[l] for l in range(h))
        c = sum(1 / g[l] for l in range(h) if g[l] >= 2)
        Ls = lstar(A, c, nu1, delta)
        V = -nu1 * delta * c + math.sqrt((nu1 * delta * c) ** 2 + 2 * nu1 * delta * A)
        eps = [rnd.uniform(0, 2) * V / (g[l] * L[l]) for l in range(h)]
        eps = [min(e, beta - s / g[l]) for l, e in zip(range(h), eps)]
        worst = 0.0
        for r in range(1, k + 1):
            for S in itertools.combinations(range(k), r):
                window = []
                for l in range(h):
                    hit = len({j // sizes[l] for j in S})
                    window += [(nu1 - s + hit * (s / g[l] + eps[l]), L[l] / n)] * n
                worst = max(worst, loss_var(window, nu1, s, r * beta, delta))
        assert worst >= Ls - 1e-6, (worst, Ls)
        best = min(best, worst / Ls)
    print("ok near share", sizes, trials, "min worst/L* %.3f" % best)

if __name__ == "__main__":
    # loss_var agrees with loss on uniform steps
    w = [random.Random(0).uniform(0, 3) for _ in range(50)]
    assert abs(loss_var([(f, 0.1) for f in w], 2.0, 0.5, 1.0, 0.3) - loss(w, 2.0, 0.5, 1.0, 0.3, 5.0, 0.1)) < 0.05
    check([1, 2, 4], seed=7)        # g = 2 groups of b = 2
    check([1, 3, 6], seed=8)        # g = 2 groups of b = 3
    check([1, 2, 6], seed=9)        # g = 3 groups of b = 2
    check([1, 2, 4, 8], seed=10, trials=15)   # three levels
    check_near_share([1, 2, 4], seed=11)
    check_near_share([1, 2, 6], seed=12)
    check_near_share([1, 2, 4, 8], seed=13, trials=30)
