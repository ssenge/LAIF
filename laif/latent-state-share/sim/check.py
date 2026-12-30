"""Theorems 1 to 3 of ../README.md: Theorem 1 on random reversible chains with noisy frames and arbitrary encoders: exact finite sums, plus one simulated nonlinear case. Asserts."""
import numpy as np
r = np.random.default_rng(0); gap = []
for _ in range(500):
    n, m = r.integers(2, 8), r.integers(2, 12)
    S = r.random((n, n))**3; S = S + S.T + np.diag(r.random(n)*5); pi = S.sum(1)/S.sum(); P = S/S.sum(1, keepdims=True)
    K = r.dirichlet(np.ones(m)*.3, n); f = r.normal(size=m)
    g = K @ f; mean = pi @ g; var = pi @ (K @ f**2) - mean**2; g = g - mean; share = pi @ g**2 / var
    c = [0] + [(pi*g) @ np.linalg.matrix_power(P, h) @ g / var for h in range(1, 7)]
    b = [np.array(c[1:k+1]) @ np.linalg.pinv([[c[i+j] for j in range(1, k+1)] for i in range(1, k+1)], rcond=1e-9) @ np.array(c[1:k+1]) for k in (1, 2, 3)]
    assert all(x <= share + 1e-6 for x in b) and all(abs(x) <= share + 1e-9 for x in c[1:]) and b[0] <= b[1] + 1e-6
    gap.append([x/share for x in b])
print("median bound / true share, k = 1, 2, 3:", np.median(gap, 0).round(3))
for k in (1, 2, 3):                            # Theorem 2: Gauss rule of x dm, then the two-state chains of the proof
    for _ in range(200):
        x, w = r.uniform(.05, 1, k+3), r.random(k+3); c = np.array([w @ x**h for h in range(2*k+1)])
        H = c[np.add.outer(np.arange(1, k+1), np.arange(1, k+1))]; low = c[1:k+1] @ np.linalg.solve(H, c[1:k+1])
        a = np.linalg.solve(H, c[1:k+1])   # zeros of q(x) = 1 - sum a_j x^j
        nodes = np.real(np.roots(np.r_[-a[::-1], 1])); mass = np.linalg.solve(np.vander(nodes, k, increasing=True).T * nodes, c[1:k+1])
        assert nodes.min() > 0 and nodes.max() <= 1 + 1e-9 and mass.min() > 0
        assert all(abs(mass @ nodes**h - c[h]) < 1e-6 for h in range(1, 2*k+1)) and abs(mass.sum() - low) < 1e-6 and low <= c[0] + 1e-9
for _ in range(200):                           # Theorem 3
    n, d = r.integers(3, 8), r.integers(1, 4); S = r.random((n, n)); S = S + S.T; pi = S.sum(1)/S.sum(); P = S/S.sum(1, keepdims=True)
    g = r.normal(size=(n, d)); g = g - pi @ g; C = [g.T @ (pi[:, None]*np.linalg.matrix_power(P, h) @ g) for h in range(3)]
    assert np.allclose(C[1], C[1].T) and np.linalg.eigvalsh(C[0] - C[1] @ np.linalg.pinv(C[2], rcond=1e-10) @ C[1]).min() > -1e-7
P = .6*np.eye(3) + .4*np.roll(np.eye(3), 1, 1); g = np.sqrt(2)*np.cos(2*np.pi*np.arange(3)/3)   # not reversible
rho = [g @ np.linalg.matrix_power(P, h) @ g / 3 for h in range(3)]; assert np.allclose(rho, [1, .4, .04])
e = r.normal(size=10**6); z = e[:-1] + 2*e[1:]; print("action reads the frame noise: share 0.2, rho_1 %.3f" % np.corrcoef(z[1:], z[:-1])[0, 1])
T = 200000                                     # two signals, nonlinear encoder; true share by averaging over fresh noise
s = np.zeros((T, 2)); e = r.normal(size=(T, 2)); ph = np.array([.97, .6])
for t in range(1, T): s[t] = ph*s[t-1] + np.sqrt(1-ph**2)*e[t]
for sg in (.3, 1., 3.):
    F = lambda: np.tanh(s[:, 0] + sg*r.normal(size=T)) + .5*(s[:, 1] + sg*r.normal(size=T))**2
    z, z2 = F(), F(); true = np.cov(z, z2)[0, 1]/z.var(); a = z - z.mean()
    rho = [1] + [np.mean(a[h:]*a[:-h])/a.var() for h in range(1, 5)]
    print("noise", sg, "true share %.3f" % true, "k=1 %.3f" % (rho[1]**2/rho[2]), "k=2 %.3f" % (np.array(rho[1:3]) @ np.linalg.solve([[rho[2], rho[3]], [rho[3], rho[4]]], rho[1:3])), "|rho_1| %.3f" % rho[1])
