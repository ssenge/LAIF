"""Checks for the three-layer theorem: identities of the exact chart, symmetry fields, P_0, and random starts of the flow."""
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(1)

def split(X, r):
    A = X[:r, :r]; Ai = np.linalg.inv(A)
    return A, Ai @ X[:r, r:], X[r:, :r] @ Ai, X[r:, r:] - X[r:, :r] @ Ai @ X[:r, r:]

def chart_identity():
    """L = |u|^2/2 + |XYZ + w_u - M22|^2/2 near a critical point of rank r = 1."""
    d, h2, h1, d0, r = 4, 3, 3, 4, 1
    M = np.diag([3.0, 2.0, 1.0, 0.0])
    W3, W2, W1 = np.zeros((d, h2)), np.zeros((h2, h1)), np.zeros((h1, d0))
    W3[0, 0], W2[0, 0], W1[0, 0] = 1.5, 1.0, 2.0
    W3, W2, W1 = (W + 0.1 * rng.standard_normal(W.shape) for W in (W3, W2, W1))
    F = W3 @ W2 @ W1
    _, b1, g1, Z = split(W1, r)
    _, b2, g2, D2 = split(W2, r)
    _, b3, g3, D3 = split(W3, r)
    P2 = W2 @ W1
    gP = P2[r:, :r] @ np.linalg.inv(P2[:r, :r])
    Y = D2 @ np.linalg.inv(np.eye(h1 - r) + g1 @ b2)
    X = D3 @ np.linalg.inv(np.eye(h2 - r) + gP @ b3)
    u11, u12, u21 = F[:r, :r] - M[:r, :r], F[:r, r:], F[r:, :r]
    w = u21 @ np.linalg.inv(F[:r, :r]) @ u12
    lhs = np.sum((F - M) ** 2)
    rhs = sum(np.sum(a ** 2) for a in (u11, u12, u21)) + np.sum((X @ Y @ Z + w - M[r:, r:]) ** 2)
    assert abs(lhs - rhs) < 1e-10

def scaling_identity():
    """<g_chi,chi> + <g_X0,X0> = <g_Y,Y> and <g_X0,X0> = |X0YZ|^2 at u = 0."""
    a, a0, b2, b1, c0 = 2, 1, 3, 2, 2
    X, Y, Z = rng.standard_normal((a + a0, b2)), rng.standard_normal((b2, b1)), rng.standard_normal((b1, a + c0))
    M = np.zeros((a + a0, a + c0)); M[0, 0], M[1, 1] = 2.0, 1.0
    E = X @ Y @ Z - M
    gX, gY = E @ (Y @ Z).T, X.T @ E @ Z.T
    assert abs(np.sum(gX * X) - np.sum(gY * Y)) < 1e-9
    assert abs(np.sum(gX[a:] * X[a:]) - np.sum((X[a:] @ Y @ Z) ** 2)) < 1e-9

def exceptional_polynomial():
    """The matrix whose determinant enters P_0 is singular at points with grad F = 0 and regular at a random point (M = 0, d = d0 = 1)."""
    def rel(w3, A, w1):
        D1, D2 = A.T @ A - np.outer(w1, w1), np.outer(w3, w3) - A @ A.T
        s = np.linalg.svd(np.kron(D1, np.eye(len(w3))) + np.kron(np.eye(len(w1)), D2), compute_uv=False)
        return s[-1] / s[0]
    w1, A = rng.standard_normal(2), rng.standard_normal((3, 2))
    A0 = A - np.outer(A @ w1, w1) / (w1 @ w1)
    assert rel(np.zeros(3), A0, w1) < 1e-13
    assert rel(rng.standard_normal(3), A, w1) > 1e-9

def flow(shape, X, Y, T=4000.0):
    """Distance of the final loss from the minimum over all weights, one random start."""
    d, h2, h1, d0 = shape
    sizes = [(d, h2), (h2, h1), (h1, d0)]; cut = np.cumsum([m * n for m, n in sizes])[:-1]
    un = lambda y: [p.reshape(s) for p, s in zip(np.split(y, cut), sizes)]
    def f(t, y):
        W3, W2, W1 = un(y); G = (W3 @ W2 @ W1 @ X - Y) @ X.T
        return -np.concatenate([(G @ (W2 @ W1).T).ravel(), (W3.T @ G @ W1.T).ravel(), ((W3 @ W2).T @ G).ravel()])
    start = 0.7 * rng.standard_normal(cut[-1] + h1 * d0)
    end = solve_ivp(f, (0, T), start, method="LSODA", rtol=1e-9, atol=1e-11).y[:, -1]
    s = np.linalg.svd(Y @ np.linalg.pinv(X) @ X, compute_uv=False)
    best = 0.5 * np.sum(s[min(shape):] ** 2) + 0.5 * np.sum((Y - Y @ np.linalg.pinv(X) @ X) ** 2)
    def gap(y):
        W3, W2, W1 = un(y)
        return 0.5 * np.sum((W3 @ W2 @ W1 @ X - Y) ** 2) - best
    assert gap(start) > 0.1
    return gap(end)

for _ in range(50):
    chart_identity(); scaling_identity(); exceptional_polynomial()
print("identities: ok")
for shape in [(3, 2, 2, 3), (3, 3, 2, 3), (2, 4, 1, 3), (3, 3, 3, 3)]:
    gaps = []
    for _ in range(5):
        X = rng.standard_normal((shape[3], 6)); Y = rng.standard_normal((shape[0], 6))
        gaps.append(flow(shape, X, Y))
    assert min(gaps) > -1e-7 and max(gaps) < 1e-4, (shape, gaps)
    print(shape, "largest distance from the minimum: %.1e" % max(gaps))
