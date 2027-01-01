"""Exact checks (rational arithmetic) of the constants in Theorems 14 and 15. Uses the simulators in this folder."""
import os, random, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mlinks, relay, sp, tree


def split(nus, D, T, f=None):
    """One split, step inflow f = [(start, rate), ...]. Returns Q(T), sup Q, switch list of C."""
    k = len(nus); Fc = sum(nus); f = f or [(F(0), Fc)]
    w = [F(0)] * k; t = F(0); A = C = 0; up = []; sw = [(t, 0)]; sup = F(0); E = [F(0)] * k
    while t < T:
        while up and up[0][0] <= t:
            E[C] = t + w[C]; C = up.pop(0)[1]; sw.append((t, C))
        r = [x for s, x in f if s <= t][-1]
        rate = [((r if e == C else 0) / nus[e] - 1) if w[e] > 0 or (e == C and r > nus[e]) else F(0) for e in range(k)]
        b = min(range(k), key=lambda e: (w[e], rate[e], e))
        if (w[b], rate[b]) < (w[A], rate[A]): A = b; up.append((t + D, b))
        sup = max(sup, sum(x * n for x, n in zip(w, nus)))
        M = min(E[e] for e in range(k) if e != C)
        for e in range(k):
            if e != C:
                assert w[e] == max(0, E[e] - t) and E[e] <= max(t, M) + Fc / nus[e] * D      # expiry invariant
        cand = [T] + [x[0] for x in up[:1]] + [s for s, _ in f if s > t]
        for e in range(k):
            if w[e] > 0 and rate[e] < 0: cand.append(t - w[e] / rate[e])
            if rate[e] < rate[A] and w[e] > w[A]: cand.append(t + (w[e] - w[A]) / (rate[A] - rate[e]))
        t1 = min(cand); w = [x + y * (t1 - t) for x, y in zip(w, rate)]; t = t1
    assert all(y[0] - x[0] >= D for x, y in zip(sw, sw[1:]))
    return sum(x * n for x, n in zip(w, nus)), sup, sw


rng = random.Random(1); n = 0
for m in range(2, 13):                                               # m equal links
    Q, _, starts, _, _ = mlinks.run(m, F(1), F(1), F(60 * m))
    assert F(m * m, 2) - F(1, 100) <= Q <= m * (m - 1)
    N = len(starts) - 1; assert starts[-1] / N >= F(m, m - 1) - F(2 * m, N)   # mean holding length m/(m-1)
for it in range(120):                                                # one split, any capacities, inflow with a deficit
    k = rng.randint(2, 6) if it % 3 else 2; nus = [F(rng.randint(1, 6)) for _ in range(k)]; Fc = sum(nus)
    D = F(rng.randint(1, 5), rng.randint(1, 3))
    f = []; t = F(0)
    for _ in range(rng.randint(0, 12)): f.append((t, Fc * F(rng.randint(0, 6), 6))); t += F(rng.randint(1, 9), 4)
    f.append((t, Fc))
    Q, sup, sw = split(nus, D, t + 80 * k * D, f)
    assert sup <= (k - 1) * Fc * D
    lo = Fc if k == 2 else k * Fc / 2 if len(set(nus)) == 1 else sum((i + 1) * x for i, x in enumerate(sorted(nus)[::-1][:-1]))
    assert Q >= (lo - Fc / 50) * D, (nus, float(Q / D), float(lo)); n += 1
for b, h in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (4, 2)]:          # hierarchies
    W, _ = tree.run(b, h, F(1), F(1), 90 * b * h)
    print('tree', b, h, float(W)); assert F(h * b, 2) - F(1, 20) <= W <= h * (b - 1)
rs = random.Random(19); runs = 0
while runs < 40:                                                     # series-parallel networks
    net = sp.Net(); s = net.node(); t = net.node(); c = F(36)
    sp.gen(net, s, t, c, 3, rs, runs >= 20)
    outs = [[e[2] for e in net.edges if e[0] == v] for v in range(net.n)]; outs = [o for o in outs if len(o) > 1]
    if not outs: continue
    W, _, _, ok, _ = sp.run(net, s, t, c, F(1), F(300)); assert ok
    lo = sum(sum(o) if len(o) == 2 else len(o) * sum(o) / 2 if len(set(o)) == 1 else
             sum((i + 1) * x for i, x in enumerate(sorted(o)[::-1][:-1])) for o in outs) / c
    assert lo - F(1, 20) <= W <= sum((len(o) - 1) * sum(o) for o in outs) / c; runs += 1
for _ in range(60):                                                  # two links with offset delta: zeros, state bound
    nu = F(1); a = F(rng.randint(5, 60), 60); u = nu + a; D = F(1); d = a * a * D / nu**2 * F(1, rng.randint(1, 40))
    z = relay.run(F(1), d, nu, u, D, F(80) * u)
    ze, q = z[0], z[6]; H = u * D / nu
    assert all(0 <= y <= a * D for y in q)
    assert all(abs(y - a * a * D / nu) <= nu * d + F(1, 10**6) for y in q[30:])
    assert all(abs((y - x) - H) <= 2 * nu * d / u + F(1, 10**6) for x, y in zip(ze[30:], ze[31:]))
for _ in range(40):                                                  # two equal links, any load: h_{k+1} = D + (a/u) h_k
    a = F(rng.randint(1, 60), 60); u = 1 + a; h = [F(1)]; A = None
    w = [F(0), F(0)]; t = F(0); C = 0
    for _ in range(12): h.append(1 + a / u * h[-1])
    # independent event run with the table rule
    A = C = 0; up = []; sw = [F(0)]; q = [F(0), F(0)]
    while len(sw) < 12:
        while up and up[0][0] <= t: C = up.pop(0)[1]; sw.append(t); assert q[C] == 0
        r = [(u - 1) if e == C else (F(-1) if q[e] > 0 else F(0)) for e in (0, 1)]
        b = min((0, 1), key=lambda e: (q[e], r[e], e))
        if (q[b], r[b]) < (q[A], r[A]): A = b; up.append((t + 1, b))
        cand = [x[0] for x in up[:1]] + [t - q[e] / r[e] for e in (0, 1) if q[e] > 0 and r[e] < 0]
        o = 1 - A
        if r[o] < r[A] and q[o] > q[A]: cand.append(t + (q[o] - q[A]) / (r[A] - r[o]))
        t1 = min(cand); q = [q[e] + r[e] * (t1 - t) for e in (0, 1)]; t = t1
    assert [y - x for x, y in zip(sw, sw[1:])] == h[:11]
print('ok', n, 'splits', runs, 'sp networks')
