"""Checks for proofs/PROOFS.md. Run: python sim/check.py"""
import itertools, math
import numpy as np
from scipy.optimize import brentq
from scipy.special import hyp1f1, hyperu
from scipy.stats import poisson

# ---------- 1. Lemma A1: E u(s-1, y+X) <= u(s, y) on worst two- and three-point laws
def jump_laws(r, c):
    """mean zero, |X| <= r, variance in [c,1]; two-point laws and {-a,0,b}."""
    g = [r * f for f in (0.02, 0.1, 0.3, 0.6, 1.0)] + [1.0, math.sqrt(c)]
    for a, b in itertools.product([x for x in g if x <= r], repeat=2):
        vmax = a * b                       # two-point law on {-a,b}
        for v in {c, (1 + c) / 2, 1.0}:
            if v <= vmax:                  # mixed with an atom at 0 (none if v = vmax)
                w = v / vmax
                yield [(-a, w * b / (a + b)), (b, w * a / (a + b)), (0.0, 1 - w)], v
        if c <= vmax <= 1:
            yield [(-a, b / (a + b)), (b, a / (a + b))], vmax

worst, cnt = -1e9, 0
for delta, c, r in itertools.product((0.05, 0.2, 0.5), (0.05, 0.5, 0.9, 1.0), (1.0, 3.0, 20.0)):
    B, a, eta, s0 = 1 + delta, c / 2 * (1 - 1.5 * delta), delta / 8, 16 * r * r / delta**2
    for law, v in jump_laws(r, c):
        assert abs(sum(p for _, p in law) - 1) < 1e-12 and abs(sum(x * p for x, p in law)) < 1e-12 * r
        assert abs(sum(x * x * p for x, p in law) - v) < 1e-9
        for s, f in itertools.product((s0, 2 * s0, 30 * s0), np.linspace(-1, 1, 21)):
            y = f * eta * s / r
            # log ratio via expm1/log1p, so that differences of order 1/s are resolved
            ex = sum(p * math.expm1(-((2 * y * x + x * x) / s + (y + x) ** 2 / (s * (s - 1))) / (2 * B))
                     for x, p in law)
            val = s * (math.log1p(ex) - a * math.log1p(-1 / s))
            worst = max(worst, val); cnt += 1
            assert val <= 1e-9, (delta, c, r, s, y, law, val)
print(f"1. supermartingale inequality: {cnt} cases, largest s*log ratio = {worst:.2e} (<= 0)")
# arithmetic of the constants in Lemma A1
for d in np.linspace(1e-4, 0.5, 2000):
    W = (d / 8 + d * d / 16) ** 2 / 2 * 16 / 15; rho = d / 8 + d * d / 32 + W; rp = rho * math.exp(rho) / 3
    om = (1 + rp) * (1 + 4 / d) * W; ta = (1 + rp) * (1 + 4 / d) * d * d / (32 * (1 + d))
    assert (1 - om) * (1 + d) >= (1 + rp) * (1 + d / 4)
    assert (1 - om - ta) / (1 + d) >= 1 - 1.5 * d

# ---------- 2. Second moment for non-reversible chains on Z (exact up to truncation)
def meeting(kind, times, D=1500):
    """P(X1(t)=X2(t)) from o=0. State (parity of X1, X1-X2); uniformization at rate 2."""
    size = 2 * D + 1
    steps = {"A": lambda par: [(1, .5), (2, .5)],                       # homogeneous, directed
             "B": lambda par: [(1, 1.)] if par == 0 else [(1, .5), (4, .5)]}[kind]   # inhomogeneous, directed
    def step(v):
        w = np.zeros_like(v)
        for par in (0, 1):
            dif = np.arange(-D, D + 1); par2 = (par - dif) % 2
            off = v[par].copy(); off[D] = 0
            for s, p in steps(par):                                     # X1 moves, rate 1 of 2
                w[(par + s) % 2, s:] += .5 * p * off[:size - s]
            for q in (0, 1):                                            # X2 moves
                vq = np.where(par2 == q, off, 0)
                for s, p in steps(q):
                    w[par, :size - s] += .5 * p * vq[s:]
            m = v[par, D]; w[par, D] += .5 * m                          # met: one clock, rate 1 of 2
            for (s, p), (s2, p2) in itertools.product(steps(par), repeat=2):
                w[(par + s) % 2, D + s - s2] += .5 * m * p * p2
        return w
    nmax = int(2 * max(times) + 12 * math.sqrt(2 * max(times)) + 30)
    v = np.zeros((2, size)); v[0, D] = 1; met = np.empty(nmax)
    for n in range(nmax):
        met[n] = v[:, D].sum(); v = step(v)
    assert v.sum() > 1 - 1e-9
    return [float(poisson.pmf(np.arange(nmax), 2 * t) @ met) for t in times]

T = [4, 16, 64, 256, 1024]
res = {k: meeting(k, T) for k in "AB"}
for k, q in res.items():
    sc = [x * math.sqrt(t) for x, t in zip(q, T)]
    print(f"2. chain {k}: sqrt(t)*E sum m^2 =", [round(x, 4) for x in sc])
    assert all(x > y for x, y in zip(q, q[1:])) and max(sc) < 1 and abs(sc[-1] / sc[-2] - 1) < .05

# the same number from the fragmentation process itself (Claim 4.1), chain B at t = 4
rng = np.random.default_rng(1); tot = []
for _ in range(20000):
    m = {0: 1.0}; t = 0.0
    while True:
        occ = list(m); t += rng.exponential(1 / len(occ))
        if t > 4: break
        x = occ[rng.integers(len(occ))]; w = m.pop(x)
        for s, p in ([(1, 1.)] if x % 2 == 0 else [(1, .5), (4, .5)]):
            m[x + s] = m.get(x + s, 0) + p * w
    tot.append(sum(z * z for z in m.values()))
mean, se = np.mean(tot), np.std(tot) / math.sqrt(len(tot))
print(f"   fragmentation, chain B, t=4: {mean:.4f} +- {se:.4f}, pair chain {res['B'][0]:.4f}")
assert abs(mean - res["B"][0]) < 4 * se

# ---------- 3. Fixed c: exponent of the best martingale with steps 0,+-1 and variance in [c,1]
def alpha_ode(c):
    """root of (1/2)max(phi'', c phi'') + z phi'/2 + alpha phi = 0, decaying, even (heuristic for the true exponent)."""
    def z_in(al):   # inflection of 1F1(al,1/2,-z^2/2c): z phi' = -2 al phi, 1F1' = (a/b) 1F1(a+1,b+1)
        f = lambda w: 2 * w * 2 * hyp1f1(al + 1, 1.5, -w) - 2 * hyp1f1(al, .5, -w)   # w = z^2/2c
        return math.sqrt(2 * c * brentq(f, 1e-6, 1.5))
    def g(al):      # same condition for exp(-w)U(1/2-al,1/2,w), w = z^2/2, at z_in
        w = z_in(al) ** 2 / 2; A = .5 - al
        return -2 * w * (hyperu(A, .5, w) + A * hyperu(A + 1, 1.5, w)) + 2 * al * hyperu(A, .5, w)
    return brentq(g, 1e-3, .4999)

def dp(c, n):
    V = np.zeros(2 * n + 3); V[n + 1] = 1; out = {}
    for i in range(1, n + 1):
        L = np.zeros_like(V); L[1:-1] = (V[2:] + V[:-2]) / 2 - V[1:-1]
        V = V + np.maximum(L, c * L)
        out[i] = V[n + 1]
    return out

for c in (.05, .2, .5, .8):
    al, v = alpha_ode(c), dp(c, 4096)
    slope = math.log(v[2048] / v[4096]) / math.log(2)
    print(f"3. c={c}: c/2={c/2:.3f}  ODE exponent={al:.4f}  DP slope={slope:.4f}")
    assert al > c / 2 and abs(al - slope) < .01

# ---------- 4. Increments up to sqrt(n) with variance 1: no decay
for n in (10**2, 10**4, 10**6):
    assert (1 - 1 / n) ** (n - 1) > 1 / math.e
print("4. ok: jumps +-sqrt(n) with probability 1/(2n) each keep P(S_n = S_1) > 1/e")
