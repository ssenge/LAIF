"""Checks for the price of Delta-old information (two links, k routers, one rate increase).

Link 1: free-flow tau, capacity nu1, point queue; link 2: free-flow tau + delta, ample capacity.
Before t0 = 0 the total rate is nu1 - s; routers in S raise their rate by beta >= s at t0.
A rule is given by each router's link-1 rate profile on the window [0, Delta), with and without its own jump.
After the window everything is known: the best completion sends nothing to link 1 while the queue is positive and
then exactly nu1 - (other flow), so loss = delta * (link-2 volume above the optimum) + queue area.
"""
import math, random

def loss(f1_window, nu1, s, beta_total, delta, Delta, dt):
    """f1_window: list of total link-1 inflow rates per step on the window. Returns loss against the optimum,
    which puts min(nu1 - s + beta_total, nu1) on link 1 from t0 on."""
    opt_rate = min(nu1 - s + beta_total, nu1)
    q, area, deficit = 0.0, 0.0, 0.0
    for f in f1_window:
        q_new = max(q + (f - nu1) * dt, 0.0)
        area += (q + q_new) / 2 * dt if q_new > 0 or q > 0 else 0.0
        deficit += (opt_rate - f) * dt          # link-1 volume the optimum sends and we do not
        q = q_new
    # completion: drain at nu1 by sending nothing to link 1 (each drained unit restores one unit of deficit)
    area += q * q / (2 * nu1)
    deficit += q                                 # Def + q is nondecreasing: deficit after drain = deficit + q
    assert deficit >= -1e-9 or opt_rate < nu1    # with a saturated optimum the online cannot beat it on link 1
    return delta * max(deficit, 0.0) + area

def Lstar(a, k, nu1, delta):
    V = -nu1 * delta / k + math.sqrt((nu1 * delta / k) ** 2 + 2 * nu1 * delta * a)
    return V * V / (2 * nu1), V

def check(seed=1, trials=300):
    rnd = random.Random(seed)
    for _ in range(trials):
        k = rnd.randint(2, 5); nu1 = rnd.uniform(1, 3); s = rnd.uniform(0.1, 0.9) * nu1
        beta = s * rnd.uniform(1, 2); delta = rnd.uniform(0.05, 1); Delta = rnd.uniform(0.5, 4)
        n = 200; dt = Delta / n
        u0 = [(nu1 - s) / k] * k
        a = s * (1 - 1 / k) * Delta
        L, Vs = Lstar(a, k, nu1, delta)
        # closed form is the minimax of the two branches
        assert abs(L - delta * (a - Vs / k)) < 1e-9
        grid = min(max(delta * (a - v / k), v * v / (2 * nu1)) for v in [a * k * i / 4000 for i in range(4001)])
        assert grid >= L - 1e-6 and grid <= L + 1e-3 * (1 + L)
        # random rule: per router a window profile with jump (rate in [0, u0+beta]) and without (in [0, u0])
        prof1 = [[rnd.uniform(0, u0[j] + beta) if rnd.random() < 0.7 else u0[j] + beta for _ in range(n)] for j in range(k)]
        prof0 = [[rnd.uniform(0, u0[j]) if rnd.random() < 0.5 else u0[j] for _ in range(n)] for j in range(k)]
        worst = 0.0
        # world S = all
        worst = max(worst, loss([sum(prof1[j][i] for j in range(k)) for i in range(n)], nu1, s, k * beta, delta, Delta, dt))
        # worlds S = {j}
        for j in range(k):
            tot = [prof1[j][i] + sum(prof0[i2][i] for i2 in range(k) if i2 != j) for i in range(n)]
            worst = max(worst, loss(tot, nu1, s, beta, delta, Delta, dt))
        assert worst >= L - 1e-6, (worst, L)
        # share rule: each router adds s/k on link 1 during the window; worlds S of every size r
        for r in range(1, k + 1):
            tot = [nu1 - s + r * s / k] * n
            lr = loss(tot, nu1, s, r * beta, delta, Delta, dt)
            assert abs(lr - delta * s * (1 - r / k) * Delta) < 1e-6
            assert lr <= delta * a + 1e-9
    print("ok", trials)

if __name__ == "__main__":
    check()

def check_backloaded(seed=2, trials=200):
    """Near-optimal symmetric rules: base u0 on link 1, extra volume c per router put at the end of the window."""
    rnd = random.Random(seed)
    for _ in range(trials):
        k = rnd.randint(2, 5); nu1 = rnd.uniform(1, 3); s = rnd.uniform(0.1, 0.9) * nu1
        beta = s * rnd.uniform(1, 3); delta = rnd.uniform(0.05, 1); Delta = rnd.uniform(0.5, 6)
        n = 600; dt = Delta / n; u0 = (nu1 - s) / k; a = s * (1 - 1 / k) * Delta
        L, _ = Lstar(a, k, nu1, delta)
        best = math.inf
        for c in [s * Delta / k + x * (beta * Delta - s * Delta / k) / 40 for x in range(41)]:
            more = c - s * Delta / k                       # share s/k spread, the rest back-loaded at rate beta - s/k
            steps = min(n, int(round(more / ((beta - s / k) * dt)))) if beta > s / k else 0
            extra = [s / k] * (n - steps) + [beta] * steps
            p1 = [u0 + e for e in extra]
            w_all = loss([k * p for p in p1], nu1, s, k * beta, delta, Delta, dt)
            w_one = loss([p + (k - 1) * u0 for p in p1], nu1, s, beta, delta, Delta, dt)
            best = min(best, max(w_all, w_one))
        assert best >= L - 1e-6 and best <= delta * a + 1e-6, (best, L, delta * a)
    print("ok backloaded", trials)

if __name__ == "__main__":
    check_backloaded()

def check_falls(seed=3, trials=300):
    """Rate falls: random rules against the averaged r-subset bound, and the equal-share rule."""
    from itertools import combinations
    rnd = random.Random(seed); done = 0
    for _ in range(trials):
        k = rnd.randint(2, 5); nu1 = rnd.uniform(1, 3); beta = rnd.uniform(0.1, 1); delta = rnd.uniform(0.05, 1)
        Delta = rnd.uniform(0.5, 4); n = 100; dt = Delta / n
        w = beta * rnd.uniform(1, k + 1)
        u = [max(beta, w / k) + rnd.uniform(0, 1) for _ in range(k)]
        U = sum(u); scale = (nu1 + w) / U; u = [x * scale for x in u]       # total nu1 + w
        if min(u) < max(beta, w / k): continue
        r = rnd.randint(1, max(1, min(k, int(w // beta))))
        if r * beta > w + 1e-12: continue
        b = r * (beta - w / k) * Delta
        if b <= 0: continue
        c = 1 - r / k
        Vs = [b / c * i / 2000 for i in range(2001)] if c > 0 else [0.0]
        Lr = min(max(delta * (b - c * v), v * v / (2 * nu1)) for v in Vs)
        # random rule: profiles without fall in [0, u_j], with fall in [0, u_j - beta]
        p0 = [[rnd.uniform(0, u[j]) if rnd.random() < 0.6 else u[j] for _ in range(n)] for j in range(k)]
        p1 = [[min(p0[j][i], u[j] - beta) if rnd.random() < 0.5 else rnd.uniform(0, u[j] - beta) for i in range(n)] for j in range(k)]
        worst = loss([sum(p0[j][i] for j in range(k)) for i in range(n)], nu1, 0.0, 0.0, delta, Delta, dt)
        for S in combinations(range(k), r):
            tot = [sum((p1[j][i] if j in S else p0[j][i]) for j in range(k)) for i in range(n)]
            # optimum keeps link 1 saturated: rate nu1
            worst = max(worst, loss(tot, nu1, 0.0, 0.0, delta, Delta, dt))
        assert worst >= Lr - 1e-3 * (1 + Lr), (worst, Lr)
        # equal-share rule: before 0 router j sends u_j - w/k to link 1; a falling router moves min(beta, w/k) back
        for rr in range(1, r + 1):
            tot = [nu1 - rr * beta + rr * min(beta, w / k)] * n
            lr = loss(tot, nu1, 0.0, 0.0, delta, Delta, dt)
            assert abs(lr - delta * rr * max(beta - w / k, 0) * Delta) < 1e-6 and lr <= delta * b + 1e-9
        done += 1
    assert done >= trials // 3
    print("ok falls", done, "of", trials)

if __name__ == "__main__":
    check_falls()

def check_small_rises(seed=4, trials=200):
    """Rises of any size (beta < s allowed, k beta > s): random rules against max_r of the r-subset minimax,
    and the share rule (s/k each on link 1) with worst-case loss delta beta Delta H, H = max_r h(r)."""
    from itertools import combinations
    rnd = random.Random(seed)
    for _ in range(trials):
        k = rnd.randint(2, 5); nu1 = rnd.uniform(1, 3); s = rnd.uniform(0.1, 0.9) * nu1
        beta = s / rnd.uniform(1, k); delta = rnd.uniform(0.05, 1); Delta = rnd.uniform(0.5, 4)
        n = 100; dt = Delta / n; u0 = (nu1 - s) / k; rho = s / beta
        h = {r: min(r, rho) - r * rho / k for r in range(1, k + 1)}
        H = max(h.values())
        assert abs(H - max(h[max(1, math.floor(rho))], h[min(k, math.ceil(rho))])) < 1e-12
        assert H <= rho * (1 - rho / k) + 1e-12 or rho < 1
        Lb = max(Lstar(beta * Delta * h[r], k / r, nu1, delta)[0] for r in h if h[r] > 0)
        prof1 = [[rnd.uniform(0, u0 + beta) if rnd.random() < 0.7 else u0 + beta for _ in range(n)] for j in range(k)]
        prof0 = [[rnd.uniform(0, u0) if rnd.random() < 0.5 else u0 for _ in range(n)] for j in range(k)]
        worst = 0.0
        for r in range(1, k + 1):
            for S in combinations(range(k), r):
                tot = [sum((prof1[j][i] if j in S else prof0[j][i]) for j in range(k)) for i in range(n)]
                worst = max(worst, loss(tot, nu1, s, r * beta, delta, Delta, dt))
        assert worst >= Lb - 1e-6, (worst, Lb)
        share = max(loss([nu1 - s + r * s / k] * n, nu1, s, r * beta, delta, Delta, dt) for r in range(1, k + 1))
        assert abs(share - delta * beta * Delta * H) < 1e-6, (share, delta * beta * Delta * H)
        assert Lb <= share + 1e-9
    print("ok small rises", trials)

if __name__ == "__main__":
    check_small_rises()
