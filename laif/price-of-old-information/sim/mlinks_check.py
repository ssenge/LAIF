"""m parallel links: links 1..m-1 with point queues (tau_l, nu_l), link m ample; free-flow times increasing.
Before 0 total U0; at 0 every router of S rises by beta. Prefix i = links 1..i, N_i = nu_1+..+nu_i,
S_i = (N_i - U0)^+, delta_i = tau_{i+1} - tau_i. Claimed price: max_r sum_i delta_i Delta (min(r beta, S_i) - r S_i/k)^+.
Loss estimate for a rule = exact window part + the completion bound of the proof (a lower bound on the true loss)."""
import math, random
from itertools import combinations

def est_loss(f, nu, N, U, delta, dt):
    m = len(nu) + 1; n = len(f[0])
    q = [0.0] * (m - 1); area = 0.0
    D = [0.0] * (m - 1)
    for t in range(n):
        for l in range(m - 1):
            qn = max(q[l] + (f[l][t] - nu[l]) * dt, 0.0)
            area += (q[l] + qn) / 2 * dt; q[l] = qn
        c = 0.0
        for i in range(m - 1):
            c += f[i][t]; D[i] += (min(N[i], U) - c) * dt
    tot = area + sum(q[l] ** 2 / (2 * nu[l]) for l in range(m - 1))
    for i in range(m - 1):
        Q = sum(q[:i + 1])
        if U >= N[i] - 1e-12:
            assert D[i] + Q >= -1e-9; tot += delta[i] * (D[i] + Q)
        else:
            assert D[i] >= -1e-9; tot += delta[i] * D[i]
    return tot

def profile(rate, m, n, rnd):
    out = [[0.0] * n for _ in range(m)]
    mode = rnd.random()
    for t in range(n):
        tot = rate if rnd.random() < 0.6 else rnd.uniform(0, rate)
        w = [rnd.random() ** (1 + 3 * mode * l) for l in range(m)]
        sw = sum(w)
        for l in range(m): out[l][t] = tot * w[l] / sw
    return out

def check(seed=5, trials=150):
    rnd = random.Random(seed); hits = 0
    for _ in range(trials):
        m = rnd.randint(3, 4); k = rnd.randint(2, 4)
        nu = [rnd.uniform(0.5, 2) for _ in range(m - 1)]
        N = [sum(nu[:i + 1]) for i in range(m - 1)]
        tau = sorted(rnd.uniform(1, 3) for _ in range(m)); delta = [tau[i + 1] - tau[i] for i in range(m - 1)]
        U0 = rnd.uniform(0.2, 1.0) * N[-1]; beta = rnd.uniform(0.05, 1.0) * N[-1] / k
        Delta = rnd.uniform(0.5, 3); n = 60; dt = Delta / n
        S = [max(Nv - U0, 0.0) for Nv in N]; u0 = U0 / k
        def a(i, r): return max(min(r * beta, S[i]) - r * S[i] / k, 0.0) * Delta
        P = max(sum(delta[i] * a(i, r) for i in range(m - 1)) for r in range(1, k + 1))
        p0 = [profile(u0, m, n, rnd) for _ in range(k)]; p1 = [profile(u0 + beta, m, n, rnd) for _ in range(k)]
        worst = {}
        for r in range(1, k + 1):
            w = 0.0
            for Sset in combinations(range(k), r):
                f = [[sum((p1 if j in Sset else p0)[j][l][t] for j in range(k)) for t in range(n)] for l in range(m)]
                w = max(w, est_loss(f, nu, N, U0 + r * beta, delta, dt))
            worst[r] = w
        W = max(worst.values())
        for r in range(1, k + 1):
            A = sum(delta[i] * a(i, r) for i in range(m - 1))
            if A <= 0: continue
            c = (r / k) * sum(delta[i] * math.sqrt(N[i]) for i in range(m - 1) if a(i, r) > 0)
            lb = A - c * math.sqrt(2 * A)
            # the r-sets and the full set together
            assert max(worst[r], worst[k]) >= lb - 1e-6, (worst[r], worst[k], lb)
        # share rule: router adds s_l/k on link l in tau order until beta is used, rest on link m
        slack = [S[0]] + [S[i] - S[i - 1] for i in range(1, m - 1)]
        for r in range(1, k + 1):
            add, left = [], beta
            for l in range(m - 1):
                x = min(left, slack[l] / k); add.append(x); left -= x
            add.append(left)
            base, rem = [], U0
            for l in range(m - 1):
                x = min(rem, nu[l]); base.append(x); rem -= x
            base.append(rem)
            f = [[base[l] + r * add[l]] * n for l in range(m)]
            assert all(f[l][0] <= nu[l] + 1e-9 for l in range(m - 1))
            L = est_loss(f, nu, N, U0 + r * beta, delta, dt)       # no queue, so the estimate is exact
            assert abs(L - sum(delta[i] * a(i, r) for i in range(m - 1))) < 1e-6
        if P > 0: hits += 1
    assert hits >= trials // 2
    print("ok m links", trials, "with positive price", hits)

if __name__ == "__main__":
    check()

def check_near_share(seed=6, trials=150):
    """Share rule plus extra volume moved from link m to the fast links (constant or back-loaded): the worst of the
    r-sets and the full set stays above the bound for every r, and the share rule itself is never beaten by more
    than the second-order term."""
    rnd = random.Random(seed)
    for _ in range(trials):
        m = rnd.randint(3, 4); k = rnd.randint(2, 4)
        nu = [rnd.uniform(0.5, 2) for _ in range(m - 1)]; N = [sum(nu[:i + 1]) for i in range(m - 1)]
        tau = sorted(rnd.uniform(1, 3) for _ in range(m)); delta = [tau[i + 1] - tau[i] for i in range(m - 1)]
        U0 = rnd.uniform(0.2, 1.0) * N[-1]; beta = rnd.uniform(0.05, 1.0) * N[-1] / k
        Delta = rnd.uniform(0.5, 3); n = 60; dt = Delta / n
        S = [max(Nv - U0, 0.0) for Nv in N]
        slack = [S[0]] + [S[i] - S[i - 1] for i in range(1, m - 1)]
        def a(i, r): return max(min(r * beta, S[i]) - r * S[i] / k, 0.0) * Delta
        base, rem = [], U0
        for l in range(m - 1):
            x = min(rem, nu[l]); base.append(x); rem -= x
        base.append(rem)
        add, left = [], beta
        for l in range(m - 1):
            x = min(left, slack[l] / k); add.append(x); left -= x
        add.append(left)
        for _ in range(4):
            eps = [rnd.uniform(0, add[-1]) * rnd.random() for _ in range(m - 1)]
            if sum(eps) > add[-1] / 2: eps = [e * add[-1] / (2 * sum(eps)) for e in eps]   # back-loading doubles eps
            back = rnd.random() < 0.5
            def rates(t):
                g = (2.0 if t >= n // 2 else 0.0) if back else 1.0
                e = [x * g for x in eps]
                return [add[l] + e[l] for l in range(m - 1)] + [add[-1] - sum(e)]
            worst = {}
            for r in range(1, k + 1):
                f = [[base[l] + r * rates(t)[l] for t in range(n)] for l in range(m)]
                worst[r] = est_loss(f, nu, N, U0 + r * beta, delta, dt)   # symmetric rule: all r-sets alike
            for r in range(1, k + 1):
                A = sum(delta[i] * a(i, r) for i in range(m - 1))
                if A <= 0: continue
                c = (r / k) * sum(delta[i] * math.sqrt(N[i]) for i in range(m - 1) if a(i, r) > 0)
                assert max(worst[r], worst[k]) >= A - c * math.sqrt(2 * A) - 1e-6
    print("ok near share", trials)

if __name__ == "__main__":
    check_near_share()
