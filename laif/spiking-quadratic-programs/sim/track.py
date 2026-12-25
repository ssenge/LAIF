"""Spiking network against its limit without spikes (moving polyhedron), inputs b(t), h(t) that change all the time."""
import itertools
import numpy as np
T, dt, lam = 8.0, 5e-4, 1.0
def proj(z, G, h):
    if (G @ z >= h - 1e-12).all(): return z
    best = None
    for k in range(1, len(z) + 1):
        for S in itertools.combinations(range(len(G)), k):
            A = G[list(S)]; K = A @ A.T
            if abs(np.linalg.det(K)) < 1e-9: continue
            r = np.linalg.solve(K, h[list(S)] - A @ z)
            if (r < -1e-12).any(): continue
            y = z + A.T @ r
            if (G @ y >= h - 1e-9).all():
                d = np.linalg.norm(y - z)
                if best is None or d < best[0]: best = (d, y)
    return best[1]
for seed in range(6):
    rng = np.random.default_rng(seed); m = 2 + seed % 2; N = 4 + seed % 3
    G = rng.normal(size=(N, m)); G /= np.linalg.norm(G, axis=1)[:, None]
    C, om = rng.normal(size=(2, m)) * 2, rng.uniform(1, 4, 2)
    P, om2 = rng.normal(size=(2, m)) * .5, rng.uniform(1, 4, 2)
    b = lambda t: C[0] * np.sin(om[0] * t) + C[1] * np.cos(om[1] * t)
    p = lambda t: P[0] * np.sin(om2[0] * t) + P[1] * np.cos(om2[1] * t)   # strictly feasible, slack .3
    h = lambda t: G @ p(t) - .3
    n = int(T / dt); yc = proj(np.zeros(m), G, h(0)); path = [yc]
    for i in range(n):
        yc = proj(yc - dt * (lam * yc + b(i * dt)), G, h((i + 1) * dt)); path.append(yc)
    out = []
    for al in (.2, .1, .05, .025):
        y = path[0].copy(); e = 0; ns = 0
        for i in range(n):
            y = y - dt * (lam * y + b(i * dt)); H = h((i + 1) * dt)
            while True:
                u = G @ y - H; j = int(u.argmin())
                e = max(e, np.linalg.norm(y - path[i + 1]))
                if u[j] > 0: break
                y = y + al * G[j]; ns += 1
        assert e < 2.5 * al
        out.append(f"{e/al:.2f}({ns})")
    print("seed", seed, "m", m, "N", N, "max error/alpha (spikes):", *out, flush=True)
