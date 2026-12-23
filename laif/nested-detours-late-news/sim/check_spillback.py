"""Checks for README.md, Theorem 4: cumulative counts on roads with storage, junctions that pass vehicles in order."""
import numpy as np
r = np.random.default_rng(20)
def corridor(ds, bs, x, y, J, w, R, act, K, dt):
    """Junctions s_m .. s_1 at ds[i] roads before z (ds rising). act(i, k): share of the flow to z that s_i turns off in step k. y passes s_1 only (one junction) and does not go to z.
    Returns the waiting time at the junctions, that of traffic y, and the largest filling of the last stretch."""
    m = len(ds); q = J * w / (1 + w); L = [ds[i] - (ds[i - 1] if i else 0) for i in range(m)]; H = int(round(max(L) * max(1, 1 / w) / dt)) + 2
    A = np.zeros((m, K + H + 1)); D = np.zeros((m, K + H + 1)); past = np.arange(-H, 1) * dt * x
    for i in range(m): off = -sum(L[i + 1:]) * x; A[i, :H + 1] = past + off; D[i, :H + 1] = past + off - L[i] * x
    late = np.zeros(m); lost = own = fill = 0.0
    for k in range(K):
        t = H + k
        for i in range(m):  # i = 0: stretch from s_1 to z
            f, bw = int(round(L[i] / dt)), int(round(L[i] / w / dt)); ready = max(0, A[i, t + 1 - f] - D[i, t]) if f > 0 else 0
            if i == 0: D[0, t + 1] = D[0, t] + min(ready, R[k] * dt)
            else: arr = ready; send(i - 1, arr, k, t, A, D, L, late, J, w, q, act, dt); D[i, t + 1] = D[i, t] + arr - (late[i - 1] - send.before)
        send(m - 1, x * dt, k, t, A, D, L, late, J, w, q, act, dt); back = late[:].sum(); own += back * dt
        fill = max(fill, (A[0, t + 1] - D[0, t + 1 - int(round(L[0] / w / dt))]) / (J * L[0])); lost += late[0] * y / x * dt
    return own, lost, fill
def send(i, arr, k, t, A, D, L, late, J, w, q, act, dt):
    """Junction s_{i+1}: vehicles for z that wait there plus arr arrive; a part turns off, the rest enters stretch i if there is room; in order, so all are held up together."""
    send.before = late[i]; want = late[i] + arr; off = act(i, k); room = max(0, min(q * dt, D[i, t + 1 - int(round(L[i] / w / dt))] + J * L[i] - A[i, t])); keep = 1 - off
    go = min(want, room / keep if keep > 1e-12 else want); late[i] = want - go; A[i, t + 1] = A[i, t] + go * keep
if __name__ == "__main__":
    dt = .02; n = 0
    for case in range(60):  # part 1: any sequence, news at least as fast as the wave
        w, J, d = float(r.choice([.25, .5, 1])), float(r.uniform(3, 9)), int(r.integers(1, 7)); q = J * w / (1 + w); x = q * float(r.choice([1, r.uniform(.3, 1)])); v = w * float(r.choice([1, 2, 5])); K = int(r.integers(20, 60) / dt); lag = int(np.ceil(d / v / dt - 1e-9))
        R = np.repeat(x * r.choice([0, 1, r.random()], K), max(1, int(r.integers(1, 12) / dt)))[:K]; old = np.r_[np.full(lag, x), R][:K]
        own, lost, fill = corridor([d], None, x, 1., J, w, R, lambda i, k: 1 - old[k] / x, K, dt); assert own < 1e-6 and fill <= 1 + 1e-9, (case, own, fill); n += 1
    print("part 1: nobody waits at the junction in", n, "random sequences with news at least as fast as the wave")
    low = high = 0
    for case in range(60):  # slower news, one fall
        w, J, d = float(r.choice([.25, .5, 1])), float(r.uniform(3, 9)), int(r.integers(1, 6)); q = J * w / (1 + w); x = q * float(r.uniform(.3, 1)); c = x * float(r.choice([0, r.random()])); u = (x - c) / (J - x - c / w); assert u <= w + 1e-12; g = float(r.choice([.7, .9, 1.1, 1.4])); d = max(d, int(np.ceil(1 / u / 10))); v = u * g
        K = int(4 * d / u / dt) + 200; lag = int(round(d / v / dt)); own, _, _ = corridor([d], None, x, 1., J, w, np.full(K, c), lambda i, k: 0. if k < lag else 1 - c / x, K, dt)
        assert (own > 1e-3 * x) == (g < 1), (g, own); low += g < 1 and own > 1e-3 * x; high += g > 1 and own < 1e-6 * x
    print("one fall, news slower than the wave: blocked in", low, "cases with u > v, free in", high, "cases with u < v")
    a = b = skipped = 0
    for case in range(40):  # part 2
        w, J = float(r.choice([.5, 1])), float(r.uniform(4, 9)); m = int(r.integers(2, 4)); ds = sorted(int(z) for z in r.choice(np.arange(1, 9), m, replace=False)); x = J * w / (1 + w) * float(r.uniform(.4, 1)); bs = r.dirichlet(np.ones(m)) * x * float(r.uniform(.2, 1)); c = x - bs.sum(); v = float(r.choice([.5, 1, 2, 4])); u = (x - c) / (J - x - c / w)
        ratio = sum(bi * (di / v + di - ds[0]) for bi, di in zip(bs, ds)) / (ds[0] / u * bs.sum())
        if abs(ratio - 1) < .08: skipped += 1; continue
        lags = [int(round(di / v / dt)) for di in ds]; K = int((3 * ds[-1] / min(v, 1) + 10) / dt); base = [x - sum(bs[j] for j in range(i + 1, m)) for i in range(m)]
        flow = lambda i, k: x - sum(bs[j] for j in range(i + 1, m) if k * dt >= ds[j] / v + ds[j] - ds[i])  # what reaches s_i when all is free
        own, _, fill = corridor(ds, bs, x, 1., J, w, np.full(K, c), lambda i, k: bs[i] / max(flow(i, k), bs[i]) if k >= lags[i] else 0., K, dt); assert (own > 1e-6 * x) == (ratio > 1), (ratio, own); a += ratio > 1; b += ratio < 1
    print("several junctions: blocked in all", a, "cases above the condition, free in all", b, "cases below;", skipped, "within 8% of it left out")
    for d, J, w, x, c, T in ((2, 8., 1., 2., 0., 10.), (3, 8., 1., 2.5, 1., 15.), (2, 9., .5, 1.5, 0., 16.)):  # part 3
        u = (x - c) / (J - x - c / w); K = int(T / dt); y = 1.; assert x + y <= J * w / (1 + w); _, lost, _ = corridor([d], None, x, y, J, w, np.full(K, c), lambda i, k: 0., K, dt); want = y / 2 * (1 - c / x) * (T - d / u) ** 2; assert abs(lost - want) < .03 * want; print(f"late decision at {T}: traffic past the junction waits {lost:.2f}, formula {want:.2f}")
        lag = int(np.ceil(d / u / dt)) - 1; _, near, _ = corridor([d], None, x, y, J, w, np.full(K, c), lambda i, k: 0. if k < lag else 1 - c / x, K, dt); assert near < 1e-6, near  # near junction, v = u
