"""Checks for Theorem 1 (every step sequence, d = 2) and Theorem 2 (d = 1) of proofs/PROOFS.md. mu = G = 1 throughout."""
import math, itertools
import numpy as np
rng = np.random.default_rng(321)
pos = lambda v: v if v > 0 else 0.0

def poly(T, Lam):                                   # schedule of Theorem 2
    u = T - np.arange(1, T + 1)
    return 3 * Lam / (T * (T + 1) * (T + 2)) * (u + 1.) * (u + 2)

def grad(x1, x2, K):                                # Theorem 1: h = K/2, eps^2 = 1/K
    e, h = K ** -.5, K / 2
    p, m = pos(x2 + e * x1), pos(-x2 + e * x1)
    return x1 + e * h * (p + m), x2 + h * (p - m)

def F(x1, x2, K):
    e, h = K ** -.5, K / 2
    return (x1 * x1 + x2 * x2) / 2 + h / 2 * (pos(x2 + e * x1) ** 2 + pos(-x2 + e * x1) ** 2)

def signs(n):
    return [1.] * (n // 2) + [0.] * (n % 2) + [-1.] * (n // 2)

def lower_run(eta, n, K, kap, z0=None):
    """Runs the instance; asserts the key inequality and F >= D^2/882 /K at EVERY iterate; returns K*F(x_T)."""
    zi = 1 / (21 * K); z0 = zi if z0 is None else z0
    x1, x2 = -z0 * math.sqrt(K), 0.
    s = signs(n); de = 1 / (4 * K); be = 1.5
    vm = be / kap
    D = math.exp(math.log(1 - vm) / vm * be * (1 + 3 * K / kap))      # (1-v) >= exp(v ln(1-vm)/vm), v <= vm
    X = [x2]; lo = math.inf
    for t, e in enumerate(eta):
        g1, g2 = grad(x1, x2, K)
        assert abs(g2) <= (1 + K / 2) * abs(x2) + 1e-12
        x1, x2 = x1 - e * g1, x2 - e * (g2 + s[t % n]); X.append(x2)
        lo = min(lo, F(x1, x2, K) * K)
    if z0 >= zi: assert lo >= D * D / 882 * (1 - 1e-9), (lo, D * D / 882)
    # key inequality (1.3), bad-time bound (1.4)
    W = np.append(np.cumprod((1 - be * eta)[::-1])[::-1][1:], 1.); good = 0.; bad = 0.
    for k in range(K):
        ee = eta[k * n:(k + 1) * n]; ta = np.cumsum(ee); a, b, c = ta[n // 2 - 1], ta[n - n // 2 - 1], ta[-1]
        for j in range(n):
            q = min(de, ta[j], a - ta[j]) if j < n // 2 else (0 if j < n - n // 2 else min(de, ta[j] - b, c - ta[j]))
            if q >= de * (1 - 1e-9): good += W[k * n + j] * ee[j]
            else: bad += ee[j]
    assert bad <= K * (4 * de + 3 / kap) + 1e-9
    assert de * good <= 1.75 * np.sum(W * eta * np.abs(X[:-1])) + 1e-12
    return F(x1, x2, K) * K

# convexity / smoothness of F: gradient monotone with constants 1 and 1+K
for _ in range(3000):
    K = int(rng.integers(1, 40)); a, b = rng.normal(size=(2, 2)); ga, gb = np.array(grad(*a, K)), np.array(grad(*b, K))
    d, g = a - b, ga - gb
    assert g @ d >= d @ d * (1 - 1e-9) and g @ d >= g @ g / (1 + K) - 1e-9
    e = 1e-6; num = [(F(a[0] + e, a[1], K) - F(a[0] - e, a[1], K)) / 2 / e, (F(a[0], a[1] + e, K) - F(a[0], a[1] - e, K)) / 2 / e]
    assert np.allclose(num, ga, atol=1e-4)

# many step sequences, including one or two big steps per epoch and random ones
for n, K, kap in [(2, 1, 2), (2, 8, 16), (3, 5, 10), (7, 4, 8), (40, 8, 16), (41, 16, 40), (200, 4, 64), (300, 10, 20)]:
    T = n * K
    for r in range(25):
        kind = r % 5; eta = np.zeros(T)
        if kind == 0: eta = rng.uniform(0, 1 / kap, T)
        if kind == 1: eta[rng.integers(0, n)::n] = 1 / kap
        if kind == 2: eta[rng.integers(0, n)::n] = 1 / kap; eta[rng.integers(0, n)::n] = 1 / kap
        if kind == 3: eta = np.minimum(1 / kap, rng.exponential(1 / kap, T) * (1 - np.arange(T) / T) ** rng.integers(0, 4))
        if kind == 4: eta = rng.choice([0, 1 / kap], T, p=[.8, .2])
        lower_run(eta, n, K, kap)

print("Theorem 1 instance, start at x*: K*F(x_T) for the best of power schedules (T-t+1)^p, total mass Lam")
print("   K  kappa    n   p=0      p=1      p=2      p=4    | quadratic part only, p=2")
for K, kap in [(4, 16), (8, 32), (16, 64), (32, 128), (16, 256), (4, 256)]:
    n = math.ceil(6 * 8 * kap / K / 2) * 2; T = n * K; row = []
    for p in (0, 1, 2, 4):
        best = math.inf
        for Lam in (2, 4, 8):
            eta = (T - np.arange(T)).astype(float) ** p; eta *= Lam / eta.sum()
            if eta.max() <= 1 / kap: best = min(best, lower_run(eta, n, K, kap, 0.))
        row.append(best)
    x2 = 0.
    for t, e in enumerate(poly(T, 8)): x2 -= e * ((1 + K / 2) * x2 + signs(n)[t % n])
    print(f"{K:4d} {kap:6d} {n:4d}  " + "  ".join(f"{v:.5f}" for v in row) + f"  | {K*(1+K/2)*x2*x2/2:.2e}")

# Theorem 2: d = 1, random piecewise linear F', random orders; start at x* and away from it
worst = 0.
for r in range(120):
    kap = float(rng.choice([4, 16, 64])); K = int(rng.choice([2, 4, 8, 16, 32])); Lam = float(rng.choice([1, 2, 4]))
    n = max(2, math.ceil(3 * kap * Lam / K)); T = n * K; eta = poly(T, Lam); assert eta.max() <= 1 / kap + 1e-12
    m = int(rng.integers(1, 6)); br = np.sort(np.append(rng.normal(size=m) * rng.choice([.1, 1, 3]) / K, 0.))
    sl = rng.choice([1., kap, rng.uniform(1, kap)], len(br) + 1); i0 = int(np.searchsorted(br, 0.))
    val = np.concatenate([[0.], np.cumsum(np.diff(br) * sl[1:-1])]); val -= val[i0]
    B, V, S = br.tolist(), val.tolist(), sl.tolist()
    def g(x):
        i = sum(x > b for b in B)
        return V[0] + S[0] * (x - B[0]) if i == 0 else V[i - 1] + S[i] * (x - B[i - 1])
    a = rng.uniform(-1, 1, n) if r % 2 else np.array(signs(n)); a -= a.mean(); a /= max(1, abs(a).max())
    x0 = 0. if r % 3 else float(rng.normal()); x = x0
    fixed = np.sort(a) * rng.choice([-1, 1])
    for k in range(K):
        o = fixed if r % 4 < 3 else rng.permutation(a)
        for j in range(n): x -= eta[k * n + j] * (g(x) + o[j])
    pts = np.array(sorted([0., x] + [b for b in B if min(0, x) < b < max(0, x)]))
    gv = np.array([g(p) for p in pts]); Fx = abs(np.sum((gv[1:] + gv[:-1]) / 2 * np.diff(pts)))
    bound = 6 * Lam ** (2 / 3) / K ** 2 if x0 == 0 else 12 * Lam ** (2 / 3) / K ** 2 + kap * math.exp(-2 * Lam) * x0 * x0
    assert Fx <= bound; worst = max(worst, Fx / bound)
print("Theorem 2: largest observed/bound", round(worst, 4))
print("ALL CHECKS PASSED")
