"""Builds F of (10) on R^2 x R^2, evaluates phi0 by its concave maximisation over the simplex, runs unit-step Alt-GDA, estimates the constants."""
import math, sys
import numpy as np
rng = np.random.default_rng(7)

class Fun:
    def __init__(s, l1, l2, t, m1, m2):
        s.Lam = min(l1 / 2, l2 / 2, t); s.lam = 1 / s.Lam; s.m1, s.m2, s.l1, s.l2, s.t = m1, m2, l1, l2, t
        assert max(m1, m2) <= (t / 10) ** 4 * s.Lam * (1 + 1e-12)
        N = 6
        while 2 * math.sin(math.pi / N) > t / 2 + 1e-14: N += 1
        s.N = N; w = np.exp(2j * np.pi / N); k = np.arange(N); s.b = 1 - w; s.w = w
        sg = 1 - math.cos(2 * math.pi / N); P = sg / (8 * s.lam); s.P = P
        H = s.lam / 2 * ((P + m1) ** 2 + (P + m2) ** 2); d = (P * sg - H + 2 * (m1 + m2) + H) / 2
        x = np.r_[w**k, w ** (k + 1)]; y = np.r_[w**k, w**k]
        p = np.r_[-m1 * w**k, P * w ** (k + 1)]; q = np.r_[-P * w**k, m2 * w**k]
        r = lambda z: np.stack([z.real, z.imag])
        s.X, s.Y, s.p, s.q = r(x), r(y), r(p), r(q)
        s.W = s.Y + s.lam * s.q
        s.c0 = np.r_[np.zeros(N), np.full(N, d)] - (s.p * s.X).sum(0) + s.lam / 2 * ((s.p**2).sum(0) + (s.q**2).sum(0))
        s.A = np.vstack([math.sqrt(s.lam) * s.p, s.W / math.sqrt(s.lam)])     # quadratic part: |A alpha|^2 / 2
    def solve(s, x, y):
        """max c'alpha - |A alpha|^2/2 on the simplex, primal active set; returns alpha and the duality gap."""
        c = s.c0 + s.p.T @ x + s.W.T @ y / s.lam
        A = s.A; J = len(c); al = np.zeros(J); al[np.argmax(c - (A**2).sum(0) / 2)] = 1; S = [int(np.argmax(al))]
        for it in range(2000):
            g = c - A.T @ (A @ al)
            j = int(np.argmax(g)); gap = g[j] - g @ al
            if gap < 1e-13: break
            if j not in S: S.append(j)
            for _ in range(200):
                B = A[:, S]; n = len(S)
                K = np.block([[B.T @ B, np.ones((n, 1))], [np.ones((1, n)), np.zeros((1, 1))]])
                sol = np.linalg.lstsq(K, np.r_[c[S], 1], rcond=1e-13)[0][:n]
                cur = al[S]; dr = sol - cur; neg = dr < -1e-300
                step = min(1.0, (cur[neg] / -dr[neg]).min()) if neg.any() else 1.0
                new = cur + step * dr; al[:] = 0; al[S] = np.maximum(new, 0); al /= al.sum()
                if step >= 1.0: break
                S = [i for i in S if al[i] > 1e-15]
                if len(S) <= 1: break
        g = c - A.T @ (A @ al)
        return al, g.max() - g @ al, c @ al - ((A @ al) ** 2).sum() / 2 - y @ y / (2 * s.lam)
    def grad(s, z):
        x, y = z[:2], z[2:]; al, gap, v = s.solve(x, y); s.maxgap = max(getattr(s, "maxgap", 0), gap)
        B = np.array([[s.b.real, -s.b.imag], [s.b.imag, s.b.real]])
        return B @ y + s.p @ al + s.m1 * x, B.T @ x + (s.W @ al - y) / s.lam - s.m2 * y, x @ B @ y + v + s.m1 / 2 * x @ x - s.m2 / 2 * y @ y
    def step(s, z, sa=1.0, sb=1.0):
        gx = s.grad(z)[0]; h = np.r_[z[:2] - sa * gx, z[2:]]; gy = s.grad(h)[1]; return np.r_[h[:2], h[2:] + sb * gy]
    def radius(s):
        """largest ball around the data points on which the vertex stays the maximiser (exact: affine inequalities)."""
        J = s.X.shape[1]; best = 9.
        for j in range(J):
            x, y = s.X[:, j], s.Y[:, j]; g = s.c0 + s.p.T @ x + s.W.T @ y / s.lam - s.A.T @ s.A[:, j]
            for i in range(J):
                if i != j: best = min(best, (g[j] - g[i]) / math.hypot(np.linalg.norm(s.p[:, i] - s.p[:, j]), np.linalg.norm(s.W[:, i] - s.W[:, j]) / s.lam))
        return best

def test(l1, l2, t, f1, f2, pairs, laps):
    M = (t / 10) ** 4 * min(l1 / 2, l2 / 2, t); s = Fun(l1, l2, t, f1 * M, f2 * M); N = s.N; R = s.radius(); assert R > 0
    om = lambda k: np.array([(s.w**k).real, (s.w**k).imag] * 2)
    # prescribed gradients and exact orbit
    z = om(0)
    for k in range(3 * N): z = s.step(z); assert np.abs(z - om(k + 1)).max() < 1e-9
    n = s.m2 + s.Lam; Mx = np.array([[1 - s.m1, -s.b], [np.conj(s.b) * (1 - s.m1), 1 - n - abs(s.b) ** 2]]); rho = np.abs(np.linalg.eigvals(Mx)).max(); assert rho < 1
    # attraction from perturbed starts inside the affine ball and outside it
    res = []
    for size in (0.2 * R, R, 5 * R):
        e = rng.normal(size=4); z = om(0) + size * e / np.linalg.norm(e); K = laps * N
        for k in range(K): z = s.step(z)
        res.append(np.linalg.norm(z - om(K)) / size)
    # nearby steps (Lemma 7)
    z = om(0); low = 9; eps = 1e-3 * R * (1 - rho)
    for k in range(4 * N): z = s.step(z, 1 + eps, 1 - eps); low = min(low, np.linalg.norm(z))
    # constants from random pairs, near and far; also finite differences of the value
    C = dict(scx=9., scy=9., Lx=0., Ly=0., cx=0., cy=0.); fd = 0
    for _ in range(pairs):
        z = rng.normal(size=4) * rng.choice([.3, 1, 2]); h = rng.choice([1e-2, .1, 1.]); d = rng.normal(size=2) * h; u = rng.normal(size=2) * h
        g0, g1, g2 = s.grad(z), s.grad(z + np.r_[d, 0, 0]), s.grad(z + np.r_[0, 0, u]); nd, nu = np.linalg.norm(d), np.linalg.norm(u)
        C['scx'] = min(C['scx'], (g1[0] - g0[0]) @ d / nd**2); C['scy'] = min(C['scy'], -(g2[1] - g0[1]) @ u / nu**2)
        C['Lx'] = max(C['Lx'], np.linalg.norm(g1[0] - g0[0]) / nd); C['Ly'] = max(C['Ly'], np.linalg.norm(g2[1] - g0[1]) / nu)
        C['cx'] = max(C['cx'], np.linalg.norm(g2[0] - g0[0]) / nu); C['cy'] = max(C['cy'], np.linalg.norm(g1[1] - g0[1]) / nd)
        v = rng.normal(size=4); e = 1e-5; fd = max(fd, abs((s.grad(z + e * v)[2] - s.grad(z - e * v)[2]) / (2 * e) - np.r_[g0[0], g0[1]] @ v))
    tol = 1e-7
    assert C['scx'] >= s.m1 - tol and C['scy'] >= s.m2 - tol and C['Lx'] <= l1 + tol and C['Ly'] <= l2 + tol and max(C['cx'], C['cy']) <= t + tol
    g = s.grad(np.zeros(4)); assert max(np.abs(g[0]).max(), np.abs(g[1]).max()) < 1e-9     # saddle point at 0
    print(f"l=({l1},{l2}) t={t} N={N} m=({s.m1:.1e},{s.m2:.1e}) affine radius={R:.1e} rho(M)={rho:.5f} err/start after {laps} laps={['%.1e' % r for r in res]} "
          f"nearby-step min|z|={low:.4f} fd err={fd:.0e} gap={s.maxgap:.0e}\n    " + " ".join(f"{k}={v:.4g}" for k, v in C.items()), flush=True)

if __name__ == "__main__":
    q = 150 if len(sys.argv) < 2 else int(sys.argv[1])
    test(2, 2, 2, 1, 1, q, 40); test(2, 2, 1.7, 1, 1, q, 40); test(2, 2, 1.2, 1, 1e-3, q, 40); test(2, .3, 1.2, 1e-3, 1, q, 40)
    test(.2, 1.5, .8, 1, 1, q, 40); test(2, 2, .05 * 8, 1, 1, q, 25)
