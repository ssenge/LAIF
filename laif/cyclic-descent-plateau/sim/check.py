"""Checks for proofs/PROOFS.md. Run: nice -n 15 python check.py (one core)."""
import math
import numpy as np

rng = np.random.default_rng(0)


class Psi:
    """lam * Moreau envelope (parameter eta) of psi0 = max(0, sup_{0<=r<=e^q-1} (y - m(r) a)/W(r))."""
    def __init__(s, q, eta, lam=1.0):
        s.q, s.eta, s.lam, s.T = q, eta, lam, math.expm1(q)

    def mW(s, r):
        l = math.log1p(r)
        return 1 - l / s.q, 1 + r - l

    def grad(s, a, y):
        """(value, g_a, g_y, psi0(prox), r); valid where psi0(prox) > 0."""
        def F(r):
            m, W = s.mW(r)
            za, zy = a + m / W / s.eta, y - 1 / W / s.eta
            return za / s.q - r * (zy - m * za) / W
        lo, hi = 0.0, s.T
        if F(0.0) <= 0:
            hi = 0.0
        elif F(hi) >= 0:
            lo = hi
        else:
            for _ in range(60):
                mid = (lo + hi) / 2
                if F(mid) > 0: lo = mid
                else: hi = mid
        r = (lo + hi) / 2
        m, W = s.mW(r)
        za, zy = a + m / W / s.eta, y - 1 / W / s.eta
        d = (zy - m * za) / W
        assert d > 0
        return s.lam * (d + (m * m + 1) / W**2 / 2 / s.eta), -s.lam * m / W, s.lam / W, d, r


def run(p, K, eta, y0, q, lam=1.0, exact=False, strict=False):
    """Cyclic descent on f = u^2/2 + psi(v), u = sum x_j/sqrt2, v = sum b_j x_j. Returns E_k/(p R^2)."""
    P = Psi(q, eta, lam)
    th = 2 * np.pi * np.arange(1, p + 1) / p
    B = np.stack([np.cos(th), -np.sin(th)], 1) / math.sqrt(2)
    al, eps = 1 / math.sqrt(2), math.sqrt(2) * math.sin(math.pi / p)
    a, y = 0.0, float(y0)
    val, ga, gy, _, _ = P.grad(a, y)
    b = B[-1] if exact else B[0]
    u = -(b[0] * ga + b[1] * gy) / al
    R2 = 2 * u * u / p + 4 * y0**2 / p
    E = [u * u / 2 + val]
    amax = 0.0
    for k in range(K):
        a0, g0, E0 = a, math.hypot(ga, gy), E[-1]
        assert -gy <= ga <= 0
        for bx, by in B:
            if exact:                                       # zero of the directional derivative
                lo, hi = -1e3 * eps * g0, 1e3 * eps * g0
                t = 0.0
                for _ in range(60):
                    _, A, Y, _, _ = P.grad(a - bx * t, y - by * t)
                    r = al * (u - al * t) + bx * A + by * Y
                    t += r / (0.5 + eta * lam / 2)
                    if abs(r) < 1e-15: break
            else:
                t = al * u + bx * ga + by * gy
            assert abs(t) <= 3 * eps * math.hypot(ga, gy) + 1e-12
            u -= al * t; a -= bx * t; y -= by * t
            val, ga, gy, d, r = P.grad(a, y)
        E.append(u * u / 2 + val)
        assert E[-1] <= E0 + 1e-9
        if strict:                                          # inequalities of Lemma 2
            assert E0 - E[-1] <= 200 * g0**2 / p + 1e-9
            assert 1.6 * g0 <= a - a0 <= 4 * g0
            l = 1 / 1.5819767 * (1 + a / (q * (y0 + 1)))
            assert gy / lam <= 1 / l + 1e-12
    return np.array(E) / (p * R2), a


# 1. envelope formula against brute force
P = Psi(3.0, 0.5)
rr = np.expm1(np.linspace(0, 3, 4000)); mm = 1 - np.log1p(rr) / 3; WW = 1 + rr - np.log1p(rr)
psi0 = lambda a, y: max(0, ((y - mm * a) / WW).max())
for a, y in [(0, 20), (5, 20), (40, 50), (100, 60)]:
    v, ga, gy, d, r = P.grad(a, y)
    za, zy = a - ga / .5, y - gy / .5
    assert abs(psi0(za, zy) - d) < 1e-4
    for s in (1, .1, .01):
        for _ in range(300):
            da, dy = rng.normal(size=2) * s
            assert psi0(za + da, zy + dy) + .25 * ((za + da - a)**2 + (zy + dy - y)**2) >= v - 1e-4
print("envelope ok")

# 2. Lemma 2 with the constants of the proof
for lam in (1, .3):
    e, a = run(600, 100, 1 / 200, 2000, math.log(101), lam, strict=True)
    print("strict p=600 K=100 lam", lam, "E0,EK /(pR^2)", e[0], e[-1], "a_K", a)
e, a = run(600, 3, 1 / 200, 2000, math.log(101), exact=True, strict=True); print("exact steps ok", e[-1] / e[0])

# 3. looser constants: how slowly the value falls
for p in (20, 50, 100, 200):
    K = 40000 // p * 2
    e, a = run(p, K, 0.5, 6, math.log(1 + K))
    print("p", p, "K", K, "E0/(pR^2) %.4f" % e[0], "EK/E0 %.3f" % (e[-1] / e[0]), "K*EK/(p^2R^2) %.2f" % (K * e[-1] / p), "a_K %.1f" % a)

# 4. Theorem 1 on random convex functions sum softplus-type, |d| and D as in the proof
for trial in range(200):
    p = int(rng.integers(2, 9)); m = int(rng.integers(1, 6)); A = rng.normal(size=(m, p)) * np.exp(rng.normal(size=(m, 1)))
    A /= np.sqrt((A**2).sum(0))                             # f = sum log cosh(Ax): coordinate constants 1, minimizer 0
    f = lambda x: np.logaddexp(A @ x, -A @ x).sum() - m * math.log(2)
    x = rng.normal(size=p) * 3; R = D = np.linalg.norm(x); d0 = f(x)
    assert d0 <= p * R * R / 2 + 1e-12
    pot = d0 * D**(1 / (2 * p))
    for k in range(1, 60):
        g = A.T @ np.tanh(A @ x); x0 = x.copy()
        for i in range(p): x[i] -= A[:, i] @ np.tanh(A @ x)
        d = np.linalg.norm(x - x0)
        assert np.linalg.norm(g) <= math.sqrt(p * (p + 1) / 2) * d + 1e-12
        D += d; new = f(x) * D**(1 / (2 * p)); assert new <= pot + 1e-12; pot = new
        assert f(x) <= p * R * R / 2 * (1 + k)**(-1 / (4 * p + 1)) + 1e-12
print("Theorem 1 ok")

# 5. Theorem 3: equal-entry matrix
for p in (20, 50):
    for K in (p * p, 4 * p * p):
        lam = p * p / (100 * K); c = 1 - lam; ze = 0j
        for _ in range(200): ze = np.log(1 + lam * (np.exp(ze - (2j * np.pi + ze) / p) - 1))
        z = np.exp((2j * np.pi + ze) / p)
        assert abs(z**p - lam * z**(p - 1) - c) < 1e-12 and -ze.real <= 20.8 * lam / p**2
        h = z**np.arange(1, p + 1); hK = h * z**(p * K)
        ph = max(np.linspace(0, np.pi, 50), key=lambda s: np.linalg.norm((np.exp(1j * s) * hK).real))
        x = (np.exp(1j * ph) * h).real
        F = lambda x: lam * (x @ x) / 2 + c * x.sum()**2 / 2
        Rm2 = 2 * F(x) / lam; S = x.sum()
        for _ in range(K):
            for i in range(p):
                n = -c * (S - x[i]); S += n - x[i]; x[i] = n
        assert np.allclose(x, (np.exp(1j * ph) * hK).real, atol=1e-8)
        assert .0016 * p * p * Rm2 / K <= F(x) <= 2 * p * p * Rm2 / (K + 4 * p)
print("Theorem 3 ok")
