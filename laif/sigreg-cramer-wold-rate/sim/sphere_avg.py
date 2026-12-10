"""d = 3, weight w(t) = exp(-t^2/2): the directional statistic D(theta) = int |phi_hat_theta(t) - e^{-t^2/2}|^2 w dt
averaged over the sphere equals a closed-form MMD (theta.v/|v| is uniform on [-1, 1] in d = 3). Compares Monte Carlo
averages over M directions: i.i.d. uniform vs M/3 independent Haar orthonormal frames."""
import numpy as np
from scipy.special import erf
from scipy.stats import special_ortho_group
rng = np.random.default_rng(0); n = 300
Z = rng.standard_normal((n, 3)) * [1.0, 1.3, 0.7] + 0.3 * (rng.random((n, 1)) < 0.2)   # non-Gaussian sample
def D(th):
    u = Z @ th; a = u[:, None] - u[None, :]
    return (np.sqrt(2 * np.pi) * np.exp(-a ** 2 / 2).mean() - 2 * np.sqrt(np.pi) * np.exp(-u ** 2 / 4).mean() * 1
            + np.sqrt(2 * np.pi / 3))
# note: int cos(t u) e^{-t^2/2} e^{-t^2/2} dt = sqrt(pi) e^{-u^2/4}
def avg_sphere():
    V = Z[:, None, :] - Z[None, :, :]; r = np.linalg.norm(V, axis=2); r1 = np.linalg.norm(Z, axis=1)
    g1 = np.where(r > 1e-12, np.sqrt(np.pi / 2) * erf(r / np.sqrt(2)) / np.maximum(r, 1e-12), 1.0)
    g2 = np.where(r1 > 1e-12, np.sqrt(np.pi) * erf(r1 / 2) / np.maximum(r1, 1e-12), 1.0)
    return np.sqrt(2 * np.pi) * g1.mean() - 2 * np.sqrt(np.pi) * g2.mean() + np.sqrt(2 * np.pi / 3)
exact = avg_sphere()
th = rng.standard_normal((20000, 3)); th /= np.linalg.norm(th, axis=1, keepdims=True)
mc = np.mean([D(t) for t in th[:4000]])
print('sphere average closed form %.5f, Monte Carlo (4000 directions) %.5f' % (exact, mc))
assert abs(mc - exact) < 0.02 * exact
for M in [3, 12, 48]:
    iid = [np.mean([D(t) for t in th[rng.integers(0, len(th), M)]]) for _ in range(300)]
    fr = [np.mean([D(c) for _ in range(M // 3) for c in special_ortho_group.rvs(3, random_state=rng).T]) for _ in range(300)]
    print('M %2d  sd of estimate: iid %.5f  orthonormal frames %.5f  (mean %.5f / %.5f)' %
          (M, np.std(iid), np.std(fr), np.mean(iid), np.mean(fr)))
