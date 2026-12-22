"""Checks for the two-teacher ReLU landscape (numpy, scipy; fixed seeds; asserts).
Standard Gaussian input in the plane, teacher s(x_1) + s(x_2), student with m rows and output weights 1.
1. Roots of the gradient from random starts: with all rows nonzero each is a global minimum or one of the three saddle families.
2. Every saddle family has a direction of negative second derivative.
3. Gradient flow from a small perturbation of the collapsed saddle reaches loss zero."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares

V = np.eye(2)
E = np.array([1, 1]) / np.sqrt(2)
F = np.array([1, -1]) / np.sqrt(2)
S0 = np.sqrt(2) * (3 / 4 + 1 / np.pi)
SM = S0 - np.sqrt(2)


def pull(W, U):
    """2 E[ sum_u s(u.x) 1{w.x > 0} x ] for each row w of W."""
    t, a = np.arctan2(W[:, 1], W[:, 0]), np.arctan2(U[:, 1], U[:, 0])
    r = np.hypot(U[:, 0], U[:, 1])
    g = np.abs((t[:, None] - a[None] + np.pi) % (2 * np.pi) - np.pi)
    return ((np.sin(g) @ r)[:, None] * np.c_[np.cos(t), np.sin(t)] + (np.pi - g) @ U) / np.pi


def force(W):
    return (pull(W, V) - pull(W, W)) / 2


def loss(W):
    # E[s(a.x) s(b.x)] = a . E[s(b.x) 1{a.x > 0} x]
    ip = lambda A, B: (A * pull(A, B)).sum() / 2
    return (ip(W, W) - 2 * ip(W, V) + ip(V, V)) / 2


L0 = (1 + 1 / np.pi) / 2
FAM = {"+": 1 - S0**2 / 4 / L0, "-": 1 - SM**2 / 4 / L0, "+-": 1 - (S0**2 + SM**2) / 4 / L0}


def sampled_loss_check():
    r = np.random.default_rng(0)
    for _ in range(20):
        W = r.standard_normal((4, 2))
        t = (np.arange(200000) + 0.5) * 2 * np.pi / 200000
        X = np.c_[np.cos(t), np.sin(t)]
        R = np.maximum(X, 0).sum(1) - np.maximum(X @ W.T, 0).sum(1)
        assert abs(loss(W) - (R**2).mean()) < 1e-7      # E|x|^2 = 2 gives 1/2 * 2 * circle average
        k, h = r.integers(4), 1e-6
        for j in range(2):
            P = np.zeros((4, 2)); P[k, j] = h
            assert abs((loss(W - P) - loss(W + P)) / (2 * h) - force(W)[k, j]) < 1e-7


def critical_points():
    count = {"minimum": 0, "+": 0, "-": 0, "+-": 0}
    for m in (2, 3, 4, 5):
        r = np.random.default_rng(m)
        for s in range(300):
            W = r.standard_normal((m, 2)) * r.choice([0.3, 0.7, 1.2])
            if s % 3 == 0:                               # starts near the diagonal line
                W = r.choice([-1, 1], m)[:, None] * r.uniform(0.02, 1, m)[:, None] * E + 0.02 * W
            o = least_squares(lambda y: force(y.reshape(m, 2)).ravel(), W.ravel(), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=300)
            W = o.x.reshape(m, 2)
            if np.abs(o.fun).max() > 1e-10 or np.linalg.norm(W, axis=1).min() < 1e-3:
                continue
            q = loss(W) / L0
            if q < 1e-9:
                count["minimum"] += 1
                continue
            name = min(FAM, key=lambda n: abs(FAM[n] - q))
            assert abs(FAM[name] - q) < 1e-7 and np.abs(W @ F).max() < 1e-4, (m, s, q, W)
            count[name] += 1
    assert min(count.values()) > 0, count
    return count


def saddles():
    for m in (2, 3, 5):
        for name, W in (("+", np.tile(S0 / m * E, (m, 1))), ("-", np.tile(-SM / m * E, (m, 1))),
                        ("+-", np.vstack([np.tile(S0 / (m - 1) * E, (m - 1, 1)), -SM * E]))):
            assert np.abs(force(W)).max() < 1e-12 and abs(loss(W) / L0 - FAM[name]) < 1e-12
            h = 1e-4
            H = np.zeros((m, m))                          # second derivatives in the direction F of each row
            for i in range(m):
                P = np.zeros((m, 2)); P[i] = h * F
                H[:, i] = -((force(W + P) - force(W - P)) @ F) / (2 * h)
            assert np.linalg.eigvalsh((H + H.T) / 2).min() < -1e-2, (m, name)


def flow():
    worst = 0
    for m in (2, 3, 5, 8, 16):
        for s in range(4):
            z = np.random.default_rng(100 * m + s).standard_normal(m); z -= z.mean()
            n0 = S0 * E + 1e-3 * z[:, None] * F           # n = m w, time in units of 1/m
            o = solve_ivp(lambda t, y: force(y.reshape(m, 2) / m).ravel(), (0, 3000), n0.ravel(), rtol=1e-8, atol=1e-11)
            path = np.array([loss(y.reshape(m, 2) / m) / L0 for y in o.y.T])
            assert o.status == 0 and np.diff(path).max() < 1e-9 and path[0] < FAM["+"] + 1e-9
            worst = max(worst, path[-1])
    assert worst < 1e-6, worst
    return worst


if __name__ == "__main__":
    sampled_loss_check()
    print("relative loss of the saddle families", {k: round(float(v), 5) for k, v in FAM.items()})
    print("critical points found", critical_points())
    saddles()
    print("largest relative loss after the flow %.1e" % flow())
    print("all checks passed")
