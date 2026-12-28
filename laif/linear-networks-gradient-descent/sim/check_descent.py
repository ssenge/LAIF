"""Gradient descent on three-layer linear networks with X = I.

1. For random bounded sets of starts (X = I, N = 3, widths 2 and 3), step (L) of Theorem 1: along the first 200
   iterates the loss decreases by at least (1 - eta B_delta / 2) eta |grad L|^2, and at the 200th iterate of five
   starts per set eta |D^2 L| < 1.
2. Starts close to critical points that are not global minimizers and have a positive semidefinite Hessian
   leave them and reach loss below 0.001, for the steps 0.1 and 0.02.
3. Theorem 4 on two polynomials in the plane: direction, exponent p and elapsed time.
"""
import numpy as np

rng = np.random.default_rng(3)

def grad(W, M):
    A, B, C = W[:, 0], W[:, 1], W[:, 2]            # product C B A
    T = lambda Z: np.swapaxes(Z, -1, -2)
    E = C @ B @ A - M
    return (E * E).sum((-1, -2)) / 2, np.stack([T(C @ B) @ E, T(C) @ E @ T(A), E @ T(B @ A)], 1)

def hessian(W, M, h=1e-5):
    n = W.size; I = np.eye(n).reshape(n, *W.shape)
    H = (grad(W + h * I, M)[1] - grad(W - h * I, M)[1]).reshape(n, n) / (2 * h)
    return (H + H.T) / 2

op = lambda Z: np.linalg.norm(Z, 2, axis=(-2, -1))

# 1. the step bound (L)
worst = 0
for trial in range(20):
    n = 2 + trial % 2; M = rng.normal(size=(n, n)); N = 3
    W = rng.uniform(0.2, 1.5) * rng.normal(size=(40, 3, n, n))
    f, _ = grad(W, M)
    bal = max(op(np.swapaxes(W[:, j + 1], 1, 2) @ W[:, j + 1] - W[:, j] @ np.swapaxes(W[:, j], 1, 2)).max() for j in (0, 1))
    alpha = 0.5; delta = bal / alpha; LB = f.max()
    K = (np.sqrt(2 * LB) + op(M)) ** (2 / N) + (N + 1) ** 2 * delta
    Bd = 2 * np.e * N * K ** (N - 1) + np.sqrt(np.e) * N * K ** (N / 2 - 1) * op(M)
    eta = 2 * (1 - alpha) * delta / (4 * LB + (1 - alpha) * delta * Bd)
    for k in range(200):
        f, g = grad(W, M)
        W = W - eta * g
        drop = f - grad(W, M)[0]
        assert (drop >= (1 - eta * Bd / 2) * eta * (g * g).sum((1, 2, 3)) - 1e-12 * f).all()
    worst = max(worst, max(eta * np.abs(np.linalg.eigvalsh(hessian(w, M))).max() for w in W[:5]))
print("step bound (L): descent inequality holds, largest eta |D^2 L| seen: %.1e" % worst)
assert worst < 1

# 2. starts near bad critical points with positive semidefinite Hessian
O, D1, D2 = np.zeros((2, 2)), np.diag([1., 0.]), np.diag([0., 1.])
for name, M, q in [("target rank 1, zero weights", D1, (O, O, O)),
                   ("target rank 1, outer layers nonzero", D1, (D2, O, D2)),
                   ("target rank 2, one value learned", np.diag([1., .5]), (D1, D1, D1)),
                   ("equal target values, one learned", np.eye(2), (D1, D1, D1))]:
    q = np.array(q)
    f, g = grad(q[None], M)
    assert f[0] > 0.1 and np.abs(g).max() < 1e-12 and np.linalg.eigvalsh(hessian(q, M)).min() > -1e-6
    for eta in (0.1, 0.02):
        W = q + 0.1 * rng.normal(size=(200, 3, 2, 2)); steps = 0
        while grad(W, M)[0].max() > 1e-3 and steps * eta < 40000:
            W = W - eta * grad(W, M)[1]; steps += 1
        print("%-36s step %.2f: all 200 starts below loss 1e-3 after %d steps" % (name, eta, steps))
        assert grad(W, M)[0].max() <= 1e-3

# 3. the discrete secant theorem
def secant(df, f, x, eta, steps, p):
    marks = np.geomspace(steps / 100, steps, 3).astype(int); out = []
    for k in range(1, steps + 1):
        x = x - eta * df(x)
        if k in marks:
            r = np.hypot(*x); out.append((x / r, f(x) / r ** p, k * eta * r ** (p - 2)))
    (u1, l1, t1), (u2, l2, t2), (u3, l3, t3) = out
    print("p = %d: direction (%.3f, %.3f), loss / r^p = %.4f, time * r^(p-2) = %.4f" % (p, *u3, l3, t3))
    assert np.abs(u3 - u2).max() < np.abs(u2 - u1).max() < 0.2 and abs(l3 / l2 - 1) < 0.02 and abs(t3 / t2 - 1) < 0.05

# x^4 + 3 x^2 y^2 + y^4 / 2, minimum at 0, and the curved valley (y - x^2)^2 + x^6
secant(lambda z: np.array([4 * z[0] ** 3 + 6 * z[0] * z[1] ** 2, 6 * z[0] ** 2 * z[1] + 2 * z[1] ** 3]),
       lambda z: z[0] ** 4 + 3 * z[0] ** 2 * z[1] ** 2 + z[1] ** 4 / 2, np.array([.5, .6]), 0.1, 200000, 4)
secant(lambda z: np.array([-4 * z[0] * (z[1] - z[0] ** 2) + 6 * z[0] ** 5, 2 * (z[1] - z[0] ** 2)]),
       lambda z: (z[1] - z[0] ** 2) ** 2 + z[0] ** 6, np.array([.5, .1]), 0.2, 200000, 6)
