"""Proposition 5: for Sigma = rho I and Sigma_yx = tau I, on {B^T B = A A^T} the function Phi = tr(B P^{+1/2}),
P = A A^T, has derivative along the stop-gradient flow equal to the sum of squares
  tau [ sum_ij (y_i^2 + y_j^2)(O_ij - O_ji)^2 / (4(y_i + y_j)) + 1/2 sum_i y_i (1 - |row_i O|^2)
        + 1/2 sum_j y_j (1 - |col_j O|^2) ],
with y_i the nonzero singular values of A and O the compression of B P^{+1/2} to the column space of A (in the
eigenbasis of P^{1/2}). Checked against finite differences of the flow for n > m and n = m; also that the
identity fails without isotropy (a state with Phi' < 0 for a general Sigma)."""
import numpy as np
rng = np.random.default_rng(2)

def field(A, B, S, Yx, lam):
    R = B @ A @ S - A @ Yx; return -(B.T @ R + lam * A), -(R @ A.T + lam * B)
def phi(A, B):
    U, s, _ = np.linalg.svd(A, full_matrices=False); return np.trace(B @ U @ np.diag(1 / s) @ U.T)
def sos(A, B, tau):
    U, s, _ = np.linalg.svd(A, full_matrices=False)   # columns of U: eigenvectors of P^{1/2}, eigenvalues s
    O = U.T @ B @ U @ np.diag(1 / s)                   # compression of the polar factor, in that basis
    y = s; Yp = y[:, None] + y[None, :]; Y2 = y[:, None]**2 + y[None, :]**2
    return tau * (np.sum(Y2 * (O - O.T)**2 / (4 * Yp)) + 0.5 * np.sum(y * (1 - (O**2).sum(1))) + 0.5 * np.sum(y * (1 - (O**2).sum(0))))
def state(n, m):
    A = rng.normal(size=(n, m)) * rng.uniform(0.2, 2); Q, _ = np.linalg.qr(rng.normal(size=(n, n)))
    w, V = np.linalg.eigh(A @ A.T)
    return A, Q @ (V * np.sqrt(np.clip(w, 0, None))) @ V.T          # B^T B = A A^T

worst = 0.0
for trial in range(300):
    m = rng.integers(1, 5); n = m + rng.integers(0, 3); rho, tau, lam = rng.uniform(0.2, 3), rng.uniform(0.1, 2), rng.uniform(0, 0.2)
    A, B = state(n, m)
    assert np.allclose(B.T @ B, A @ A.T, atol=1e-8)
    dA, dB = field(A, B, rho * np.eye(m), tau * np.eye(m), lam); h = 1e-6
    fd = (phi(A + h * dA, B + h * dB) - phi(A - h * dA, B - h * dB)) / (2 * h)
    s = sos(A, B, tau)
    assert s >= -1e-12 and abs(fd - s) < 1e-5 * max(1, abs(s)), (n, m, fd, s)
    worst = max(worst, abs(fd - s) / max(1, abs(s)))
print("Proposition 5: finite difference = sum of squares in 300 states (n = m to m + 2, m = 1..4), max rel. err", f"{worst:.1e}")

# m = 1: the sum of squares is tau r (1 - u^2)
A, B = state(3, 1); r = np.linalg.norm(A); u = phi(A, B)
assert abs(sos(A, B, 0.7) - 0.7 * r * (1 - u**2)) < 1e-10

# without isotropy the derivative can be negative
for _ in range(2000):
    m = 2; A, B = state(2, 2); L = rng.normal(size=(2, 2)) * 3; S = L @ L.T
    dA, dB = field(A, B, S, np.eye(2), 0.05); h = 1e-6
    if (phi(A + h * dA, B + h * dB) - phi(A - h * dA, B - h * dB)) / (2 * h) < -1e-3: break
else: raise AssertionError("no negative derivative found for general Sigma")
print("general Sigma: a state with Phi' < 0 found; all checks passed")
