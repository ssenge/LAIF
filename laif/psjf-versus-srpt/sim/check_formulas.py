"""Checks for PROOF.md, Sections 2 to 7: kernel formulas against the classical formulas, block values, constant, load-dependent ratio,
Pareto limit. Symbolic (sympy), interval arithmetic (mpmath.iv) and 30-digit quadrature. Every line is an assert."""
import random
import sympy as sp
from mpmath import mp, mpf, iv, quad, log, exp, sinh, cosh, tanh, inf
mp.dps = 30

# 1. Block integrals (Section 5), symbolic. Block (p,q), l = ln((1-p)/(1-q)); shift so that 1-p = a, 1-q = a*exp(-l).
a, l, v, w, t, h = sp.symbols("a l v w t h", positive=True)
q_ = a * sp.exp(-l)                                    # variables below are 1-v, 1-w
Iw = sp.integrate((a - t) / t**2, (t, q_, a))          # int (w-p)/(1-w)^2 dw
Iv = sp.integrate((t - q_) / t**2, (t, q_, a))         # int (q-v)/(1-v)^2 dv
Iw, Iv = (sp.simplify(sp.expand_log(e, force=True)) for e in (Iw, Iv))
assert sp.simplify(Iw - (sp.exp(l) - 1 - l)) == 0
assert sp.simplify(Iv - (l - 1 + sp.exp(-l))) == 0
P, S = l + Iw / 2, l + (Iw - Iv) / 2
assert sp.simplify(P - (sp.exp(l) - 1 + l) / 2) == 0
assert sp.simplify((S - sp.sinh(l)).rewrite(sp.exp)) == 0
# in terms of the load rho of a single size
r = sp.symbols("r", positive=True)
L_ = -sp.log(1 - r)
assert sp.simplify(P.subs(l, L_) - (r / (1 - r) + L_) / 2) == 0
assert sp.simplify(S.subs(l, L_) - (2 * r + r**2 / (1 - r)) / 2) == 0
print("block values: P = (e^l-1+l)/2, S = sinh l")

# 2. Derivative of (e^l-1)/cosh l - l, and the identity behind the value L = 2 (Section 6).
phi = (sp.exp(l) - 1) / sp.cosh(l) - l
assert sp.simplify((sp.diff(phi, l) - sp.sinh(l) * (1 - sp.sinh(l)) / sp.cosh(l)**2).rewrite(sp.exp)) == 0
num = lambda x: sp.exp(x) - 1 + x
assert sp.simplify((num(2*h) - 2*sp.cosh(h)*num(h) - 2*(h-1)*(1-sp.cosh(h))).rewrite(sp.exp)) == 0
fpp = lambda x: sp.Symbol("c") * sp.sinh(x) - sp.exp(x) / 2
m = sp.symbols("m", positive=True)
assert sp.simplify((fpp(l) + fpp(m - l) - 2*sp.cosh(l - m/2)*fpp(m/2)).rewrite(sp.exp)) == 0

# 3. The constant, enclosed by interval arithmetic: psi(l) = e^l - 1 - l cosh l changes sign once (Section 5).
iv.dps = 30
psi = lambda x: iv.exp(x) - 1 - x * (iv.exp(x) + iv.exp(-x)) / 2
lo, hi = iv.mpf("1.45245"), iv.mpf("1.45255")
assert psi(lo).a > 0 and psi(hi).b < 0, (psi(lo), psi(hi))
ls = mp.findroot(lambda x: exp(x) - 1 - x * cosh(x), mpf("1.45"))
g = lambda x: (exp(x) - 1 + x) / (2 * sinh(x))
cs = g(ls)
assert abs(cs - (ls / 2) / tanh(ls / 2)) < mpf(10)**-25
coth = lambda x: (iv.exp(x) + iv.exp(-x)) / (iv.exp(x) - iv.exp(-x))
gi = lambda x: (iv.exp(x) - 1 + x) / (iv.exp(x) - iv.exp(-x))
low, up = gi(iv.mpf("1.4525")).a, (hi / 2 * coth(hi / 2)).b     # g at one point; x coth x is increasing and l* < hi
print("l* =", ls, " rho* =", 1 - exp(-ls), " c* =", cs, " proved enclosure", low, up)
assert low > iv.mpf("1.1699").b and up < iv.mpf("1.17").a and low <= cs <= up
assert abs(g(1) - exp(2) / (exp(2) - 1)) < mpf(10)**-25 and abs(g(2) - g(1)) < mpf(10)**-25

# 4. Kernel formulas against the classical formulas for continuous laws: (density, support, lambda E S = rho).
def classical(f, A, B, rho, pts=()):
    ES = quad(lambda x: x * f(x), [A, *pts, B]); lam = rho / ES
    R = lambda x: lam * quad(lambda y: y * f(y), [A, x]); M2 = lambda x: lam * quad(lambda y: y * y * f(y), [A, x])
    F = lambda x: lam * quad(f, [x, B])
    ps = quad(lambda x: lam * f(x) * (M2(x) / (2 * (1 - R(x))**2) + x / (1 - R(x))), [A, *pts, B])
    sr = quad(lambda x: lam * f(x) * ((M2(x) + x * x * F(x)) / (2 * (1 - R(x))**2) + A + quad(lambda y: 1 / (1 - R(y)), [A, x])), [A, *pts, B])
    return ps, sr
def kernel(x, rho):
    L = -log(1 - rho)
    k1 = quad(lambda w: quad(lambda v: x(v), [0, w]) / x(w) / (1 - w)**2, [0, rho])
    k2 = quad(lambda w: quad(lambda v: x(v) / (1 - v)**2, [0, w]) / x(w), [0, rho])
    return L + k1 / 2, L + (k1 - k2) / 2
mp.dps = 12
for name, f, A, B, xq in [
    ("uniform(0,1)", lambda x: mpf(1), 0, 1, lambda rho: (lambda v: mp.sqrt(v / rho))),
    ("uniform(1,3)", lambda x: mpf(1) / 2, 1, 3, lambda rho: (lambda v: mp.sqrt(1 + 8 * v / rho))),
    ("density 3x^2", lambda x: 3 * x * x, 0, 1, lambda rho: (lambda v: (v / rho)**mpf("0.25"))),
]:
    for rho in (mpf("0.5"), mpf("0.9")):
        c, k = classical(f, A, B, rho), kernel(xq(rho), rho)
        assert max(abs(c[0] - k[0]), abs(c[1] - k[1])) < mpf(10)**-7, (name, rho, c, k)
        print(name, "load", rho, "PSJF", mp.nstr(k[0], 8), "SRPT", mp.nstr(k[1], 8), "ratio", mp.nstr(k[0] / k[1], 7))
mp.dps = 30

# 5. Step functions: closed form for the kernel; random laws never beat R(rho) = max_n g(L/n); partitions into blocks do not either.
import math
def step(hs, ts):
    """loads hs of the cells, ratios ts[i] = x_i/x_{i+1}; returns (PSJF, SRPT)."""
    e = [0.0]
    for y in hs: e.append(e[-1] + y)
    L = -math.log(1 - e[-1]); p = L; s = L
    for j in range(len(hs)):
        lj = math.log((1 - e[j]) / (1 - e[j + 1])); aw = math.exp(lj) - 1 - lj; av = lj - 1 + math.exp(-lj)
        p += aw / 2; s += (aw - av) / 2; k = 1.0
        for i in range(j - 1, -1, -1):
            k *= ts[i]
            iw = hs[i] * (1 / (1 - e[j + 1]) - 1 / (1 - e[j])); iv_ = hs[j] * (1 / (1 - e[i + 1]) - 1 / (1 - e[i]))
            p += k * iw / 2; s += k * (iw - iv_) / 2
    return p, s
gf = lambda x: (math.exp(x) - 1 + x) / (2 * math.sinh(x))
Rf = lambda rho: max(gf(-math.log(1 - rho) / n) for n in range(1, 60))
rng = random.Random(1); worst = 0
for _ in range(20000):
    n = rng.randint(1, 9); rho = 1 - math.exp(-rng.uniform(0.05, 7)); z = [rng.expovariate(1) for _ in range(n)]; s_ = sum(z)
    hs = [rho * y / s_ for y in z]; ts = [rng.choice([0, 1, rng.random(), rng.random()**8, 1 - rng.random()**4]) for _ in range(n)]
    if rng.random() < .4:                                # cells equal in the log scale, the shape of the extremal laws
        Lq = -math.log(1 - rho); hs = [math.exp(-Lq * i / n) - math.exp(-Lq * (i + 1) / n) for i in range(n)]
    p, s = step(hs, ts); worst = max(worst, p / s / Rf(rho)); assert p <= Rf(rho) * s * (1 + 1e-12)
print("20000 random step laws: largest ratio / R(rho) =", worst)
for L in (0.5, 1, 1.45, 2, 2.5, 2.9, 4.4, 9):           # equal blocks attain R(rho); value at least e^2/(e^2-1) from load 1-1/e on
    rho = 1 - math.exp(-L); n = max(range(1, 60), key=lambda n: gf(L / n))
    p, s = step([math.exp(-L * i / n) - math.exp(-L * (i + 1) / n) for i in range(n)], [0] * n)
    assert abs(p / s - Rf(rho)) < 1e-12 and (L < 2 + 1e-9) <= (n == 1 or abs(L - 2) < 1e-9)
    assert L < 1 or Rf(rho) >= math.e**2 / (math.e**2 - 1) - 1e-12
    print(f"L={L} load={rho:.4f} blocks={n} R={Rf(rho):.6f}")

# 6. Pareto sizes, 1 < alpha < 2, load to 1: ratio tends to alpha(3-alpha)/2 (Section 7), largest value 9/8 at alpha = 3/2.
G, al = sp.symbols("G alpha", positive=True)
lim = (1 + 1 / (2 * (G - 1))) / (1 + 1 / (2 * (G - 1)) - 1 / (2 * (G + 1)))
assert sp.simplify(lim.subs(G, 1 / (al - 1)) - al * (3 - al) / 2) == 0
def pareto(alpha, eps):                                  # 1-w = exp(-y), d = eps/(1-w); inner integrals exact as in the proof
    G = 1 / (mpf(alpha) - 1); rho = 1 - eps; L = -log(eps)
    f = lambda y: (lambda d: ((1 - d) - rho**(1 - G) * exp(-(G - 1) * y) * (1 - d)**G) / (G - 1))(exp(y - L))
    k1 = quad(f, [0, 1, 5, 20, L / 2, L - 5, L - 1, L]); k2 = (L - rho) / (G + 1)
    return (L + k1 / 2) / (L + (k1 - k2) / 2)
for alpha in ("1.25", "1.5", "1.75"):
    target = mpf(alpha) * (3 - mpf(alpha)) / 2; seq = [pareto(alpha, mpf(10)**-e) for e in (20, 100, 1000)]
    assert abs(seq[-1] - target) < mpf("0.002") and abs(seq[1] - target) < abs(seq[0] - target)
    print("Pareto", alpha, [mp.nstr(z, 7) for z in seq], "limit", mp.nstr(target, 7))
print("all checks passed")
