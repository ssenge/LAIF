"""V3 check: parametric weights w_e(lam) = c_e + lam d_e > 0 on [a, b] -> FIFO arrival functions
A_e(t) = t + max(0, c_e + d_e eps t). On the window t in [a/eps, b/eps] every path arrival function is the line
composition of (1 + eps d_e) t + c_e. Assert: #breakpoints of the time-dependent envelope inside the window
>= #breakpoints of the parametric envelope inside (a, b), exact rationals, small eps."""
import random, itertools
from fractions import Fraction as Fr

def env_breaks(lines, a, b):
    """lines: (slope, intercept). Number of breakpoints of min_l (intercept + slope x) strictly inside (a, b)."""
    best = {}
    for s, c in lines:
        if s not in best or c < best[s]: best[s] = c
    L = sorted(best.items(), key=lambda x: -x[0]); H = []
    for s, c in L:
        while len(H) >= 2:
            (s1, c1), (s2, c2) = H[-2], H[-1]
            if (c - c2) * (s1 - s2) <= (c2 - c1) * (s2 - s): H.pop()
            else: break
        H.append((s, c))
    xs = [Fr(c2 - c1, s1 - s2) for (s1, c1), (s2, c2) in zip(H, H[1:])]
    return sum(a < x < b for x in xs)

def paths(n, E, s, t):
    adj = {}
    for (u, v) in E: adj.setdefault(u, []).append(v)
    out = []
    def go(u, seen, p):
        if u == t: out.append(list(p)); return
        for v in adj.get(u, []):
            if v not in seen: seen.add(v); p.append((u, v)); go(v, seen, p); p.pop(); seen.discard(v)
    go(s, {s}, []); return out

def check(n, W, s, t, a, b, eps):
    P = paths(n, list(W), s, t)
    par = env_breaks([(sum(W[e][1] for e in p), sum(W[e][0] for e in p)) for p in P], a, b)
    lines = []
    for p in P:
        sl, ic = Fr(1), Fr(0)                  # arrival = sl t + ic, composed edge by edge
        for e in p:
            c, d = W[e]; m = 1 + eps * d
            assert m > 0                          # FIFO
            sl, ic = m * sl, m * ic + c
        # max(0, .) inactive on the window: entry times stay in [a/eps, (b + eps*T)/eps], weights positive there
        lines.append((sl, ic))
    T = max(sum(W[e][0] + max(W[e][1], 0) * (b + 1) for e in p) for p in P)
    for e in W:
        c, d = W[e]; assert c + d * (b + eps * T) > 0 and c + d * a > 0
    tds = env_breaks([(sl - 1, ic) for sl, ic in lines], a / eps, b / eps)   # A_p(t) - t, same breakpoints
    assert tds >= par, (par, tds)
    return par, tds

def rand_w(rng, E, R=60):
    W = {}
    for e in E:
        c = rng.randint(1, R * R); d = rng.randint(-c // 2, R)   # c + d >= c/2 > 0 on [0, 1]
        W[e] = (Fr(c), Fr(d))
    return W

if __name__ == "__main__":
    rng = random.Random(7); eps = Fr(1, 10**9); mx = 0; cnt = 0
    for trial in range(300):
        if trial % 2:   # layered DAG width 3, 4 layers
            k, m = 3, 4; idx = lambda j, i: 1 + j * k + i; n = k * m + 2; t = n - 1
            E = [(0, idx(0, i)) for i in range(k)] + [(idx(m - 1, i), t) for i in range(k)] + \
                [(idx(j, i), idx(j + 1, i2)) for j in range(m - 1) for i in range(k) for i2 in range(k)]
        else:           # random digraph on 7 vertices
            n, t = 7, 6; E = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < .5]
        W = rand_w(rng, E)
        if not paths(n, E, 0, t): continue
        par, tds = check(n, W, 0, t, Fr(0), Fr(1), eps); mx = max(mx, par); cnt += 1
    print("ok", cnt, "instances, max parametric breakpoints", mx)
