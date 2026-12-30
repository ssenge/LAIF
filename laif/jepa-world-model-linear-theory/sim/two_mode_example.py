"""Population objective of the two-mode linear example of arXiv:2610.07540, Appendix A.5 (Example 1): one-step prediction + endpoint inverse dynamics,
latent size 1, 30 % passive episodes, best affine readouts. Stable-only and unstable-only encoders tie. Exact linear algebra."""
import numpy as np
mp = np.linalg.matrix_power
th = .6; T = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
A = T @ np.diag([1.25, .85]) @ T.T; B = T @ np.array([[1.], [.6]]); S0 = T @ np.diag([.01**2, .3**2]) @ T.T; q = .7 * .02**2
def losses(f, H):
    C = np.hstack([mp(A, H-1-k) @ B for k in range(H)]); assert np.linalg.matrix_rank(C) == min(2, H)
    r = S0 - np.outer(S0 @ f, S0 @ f) / (f @ S0 @ f)                       # covariance of x_0 given f x_0
    g = f @ C; g2 = f @ mp(A, H); n = g2 @ r @ g2
    e = q * (H - q * (g @ g) / (q * (g @ g) + n)) / q                      # in units of the action variance
    p = (f @ A @ r @ A.T @ f) / (f @ S0 @ f)                               # one step from x_0, relative to the latent variance
    return p, e
for H in (2, 3, 4, 5):
    row = []
    for a in (0, .05, .3, .8, 1.2, np.pi/2):                               # angle 0 unstable only, pi/2 stable only
        row.append("%.2e/%.4f" % losses(T @ np.array([np.cos(a), np.sin(a)]), H))
    u, s = losses(T[:, 0], H), losses(T[:, 1], H)
    assert abs(u[1] - (H-1)) < 1e-9 and abs(s[1] - (H-1)) < 1e-9 and max(u[0], s[0]) < 1e-12
    print("H", H, "prediction/action loss, unstable-only ... stable-only:", row)
print("tie holds")
