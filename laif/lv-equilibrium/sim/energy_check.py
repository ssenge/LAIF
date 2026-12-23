"""Energy inequality of typical-starts-energy.md along the dynamics, r = 1.

(1): V'/S <= -D|y|^2/S + gamma w.x/S, y = x - x*, without the error terms.
(10): d/dt[sum X_i - mean_t . L] = -delta.(I-B)delta, exact, checked by quadrature.
"""
import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm


def D_star(g, K):
    F = lambda u: (1 + u * u) * norm.cdf(u) + u * norm.pdf(u)
    u = brentq(lambda u: np.sqrt(F(u)) / (F(u) + g * norm.cdf(u)) - K, 1e-9, 60)
    z = K * np.sqrt(F(u)); k = K * K * norm.cdf(u) / z
    assert abs(z - 1 + g * k) < 1e-9
    return .5 * (1 - g) * (1 - (1 + g) * k)


def equilibrium(B, r):
    A = np.ones(len(r), bool); rng = np.random.default_rng(0)
    for it in range(500):
        i = np.where(A)[0]; x = np.zeros(len(r))
        x[i] = np.linalg.solve(np.eye(len(i)) - B[np.ix_(i, i)], r[i])
        u = np.where(A, x, r + B @ x); N = u > 0
        if (N == A).all():
            return x, np.where(A, 0, -u)
        ch = np.where(N != A)[0]
        if it > 15 and len(ch) > 1:
            ch = ch[rng.random(len(ch)) < .5]
        A[ch] = N[ch]
    return None


for g in (.5, .8):
    for frac in (.8, .95):
        K = frac * 2 ** .5 / (1 + g); D = D_star(g, K)
        for S, seeds in ((300, 4), (1000, 3), (2000, 2)):
            out = []; err = 0
            for sd in range(seeds):
                rng = np.random.default_rng(100 * S + sd); Z = rng.standard_normal((S, S)) / S ** .5
                p, q = (np.sqrt(1 + g) + np.sqrt(1 - g)) / 2, (np.sqrt(1 + g) - np.sqrt(1 - g)) / 2
                B = K * (p * Z + q * Z.T); r = np.ones(S); e = equilibrium(B, r)
                if e is None:
                    out.append('no equilibrium found'); continue
                xs, w = e; L = np.log(rng.uniform(.5, 1.5, S)); L0 = L.copy(); I = np.zeros(S); t = 0.; v = -9.
                n = lambda L: r - np.exp(L) + B @ np.exp(L)
                H = lambda L, I, t: np.exp(L).sum() - (I / t) @ (L - L0)
                scale = 0; e10 = 0
                while t < 30:
                    x = np.exp(L); k1 = n(L); y = x - xs
                    v = max(v, (y @ k1 + D * (y @ y) - g * (w @ x)) / (S + y @ y))
                    if x.max() > 1e5:
                        v = np.inf; break
                    dt = min(.05, .5 / x.max())
                    k2 = n(L + dt / 2 * k1); k3 = n(L + dt / 2 * k2); k4 = n(L + dt * k3)
                    Ln = L + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4); xn = np.exp(Ln)
                    xm = np.exp((L + Ln) / 2 + dt / 8 * (k1 - n(Ln)))
                    In = I + dt / 6 * (x + 4 * xm + xn); Im = I + dt / 24 * (5 * x + 8 * xm - xn)
                    if t > .5:
                        d = xm - Im / (t + dt / 2); R = -d @ (d - B @ d); scale = max(scale, abs(R))
                        e10 = max(e10, abs((H(Ln, In, t + dt) - H(L, I, t)) / dt - R))
                    L, I, t = Ln, In, t + dt
                out.append('unbounded' if v == np.inf else round(float(v), 4))
                if v < np.inf:
                    assert e10 < 1e-3 * scale; err = max(err, e10 / scale)
            print(f'gamma={g} K={frac} of the limit D={D:.4f} S={S}: largest violation of (1) {out}; (10) rel. error {err:.0e}', flush=True)
