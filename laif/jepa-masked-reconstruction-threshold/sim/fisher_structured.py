"""Theorem 10 (with asserts): local asymptotic minimax bound for the probe excess in the two-view spiked model with isotropic noise,
x_v = A s + B_v n_v + sigma e_v, parameters (A, B_1, B_2, sigma^2). Each direction orthogonal to span(A, B_1, B_2) adds
sum_i s2^2 (2 a_i^2 + s2) / (4 a_i^2 (a_i^2 + s2)^2) to n * bound: the per-direction constant of whitened latent prediction (CCA)
times s2 / (4 (a_i^2 + s2)). This holds in the spiked model of the Setting (A^T B_v = 0, B_v^T B_v = nu I, one nu for both
views; `run(..., setting=True)`, the constraints imposed on the tangent space) and in the larger model with B_v free d x q matrices.
The whole bound of the Setting's model is compared with ridge whitening (Theorem 8) at its best lambda on a grid."""
import numpy as np
from scipy.linalg import null_space
rng = np.random.default_rng(0)
def run(d, r, q, a, s2, nu, setting=False):
    Q, _ = np.linalg.qr(rng.standard_normal((d, d))); U = Q[:, :r]; V = Q[:, r:]; B1 = V[:, :q]*np.sqrt(nu); B2 = V[:, q:2*q]*np.sqrt(nu)
    A0 = U*a
    th0 = np.concatenate([A0.ravel(), B1.ravel(), B2.ravel(), [s2]])
    def un(th):
        A = th[:d*r].reshape(d, r); b1 = th[d*r:d*r+d*q].reshape(d, q); b2 = th[d*r+d*q:d*r+2*d*q].reshape(d, q); return A, b1, b2, th[-1]
    def Sig(th):
        A, b1, b2, s = un(th); I = np.eye(d); X = A @ A.T
        return np.block([[X + b1 @ b1.T + s*I, X], [X, X + b2 @ b2.T + s*I]])
    def phi(th):
        A, b1, b2, s = un(th); e = np.linalg.solve(A @ A.T + b1 @ b1.T + s*np.eye(d), A)
        return ((V.T @ e) @ np.linalg.inv(U.T @ e)).ravel()
    h = 1e-6; p = len(th0); Si = np.linalg.inv(Sig(th0)); E = np.eye(p)
    dS = [(Sig(th0 + h*E[j]) - Sig(th0 - h*E[j]))/(2*h) for j in range(p)]
    I = np.array([[0.5*np.trace(Si @ dS[j] @ Si @ dS[k]) for k in range(p)] for j in range(p)])
    G = np.array([(phi(th0 + h*E[j]) - phi(th0 - h*E[j]))/(2*h) for j in range(p)]).T
    if setting:                                             # tangent space of A^T B_v = 0, B_v^T B_v = nu I (common nu)
        def cons(th):
            A, b1, b2, s = un(th); g1, g2 = b1.T @ b1, b2.T @ b2; m = g1[0, 0]
            return np.concatenate([(A.T @ b1).ravel(), (A.T @ b2).ravel(), (g1 - m * np.eye(q)).ravel(), (g2 - m * np.eye(q)).ravel()])
        T = null_space(np.array([(cons(th0 + h*E[j]) - cons(th0 - h*E[j]))/(2*h) for j in range(p)]).T, rcond=1e-8)
        I, G = T.T @ I @ T, G @ T
    Cov = G @ np.linalg.pinv(I, rcond=1e-9) @ G.T
    S11 = A0 @ A0.T + B1 @ B1.T + s2*np.eye(d); Gam = a**2/(a**2+s2)**2; M = V.T @ S11 @ V
    return sum(Gam[i]*np.trace(M @ Cov[np.ix_([k*r+i for k in range(d-r)], [k*r+i for k in range(d-r)])]) for i in range(r))
def cr(lam, nu, d, r, q, a, s2):
    k = (a**2+s2+lam)/a**2; f = a**2/(a**2+s2)**2*(k**2*(a**2+s2)-2*k*a**2+a**2+s2)
    return np.sum(f*(q*(nu+s2)**2/(nu+s2+lam)**2 + (d-r-q)*s2**2/(s2+lam)**2))


cca_dir = lambda a, s2: np.sum(s2 * (2 * a**2 + s2) / (a**2 * (a**2 + s2)))
str_dir = lambda a, s2: np.sum(s2**2 * (2 * a**2 + s2) / (4 * a**2 * (a**2 + s2)**2))
for a, s2, q, nu in [(np.array([1.0]), .25, 1, 1e-3), (np.array([.7]), .5, 1, 3.), (np.array([1., .7]), .5, 2, 3.), (np.array([2.]), .3, 1, 20.)]:
    r = len(a); d0 = r + 2 * q + 1
    for st in [False, True]:
        b0, b1 = run(d0, r, q, a, s2, nu, st), run(d0 + 1, r, q, a, s2, nu, st)
        assert abs((b1 - b0) / str_dir(a, s2) - 1) < 1e-5, (st, b1 - b0)
    assert np.isclose(str_dir(a, s2), np.sum(s2 * (2 * a**2 + s2) / (a**2 * (a**2 + s2)) * s2 / (4 * (a**2 + s2)))) if r == 1 else True
    print(f"a {a} s2 {s2} q {q} nu {nu}: increment per direction {b1 - b0:.6f} = {str_dir(a, s2):.6f}   CCA per direction {cca_dir(a, s2):.6f}")
lams = np.linspace(0, 20, 4001)
for d, r, q, a in [(6, 1, 1, np.array([1.0])), (8, 2, 2, np.array([1.0, .7]))]:
    s2 = .25; c0 = cr(0, 0, d, r, q, a, s2)
    for nu in [0.5, 1., 10., 100., 1e4]:
        b = run(d, r, q, a, s2, nu, True); assert b <= run(d, r, q, a, s2, nu) + 1e-6
        assert b < c0 / 4; cl = [cr(l, nu, d, r, q, a, s2) for l in lams]; j = int(np.argmin(cl))
        assert b < cl[j] < c0
        print(f"d {d} r {r} q {q} nu {nu:6}: n*bound {b:7.4f}   best ridge {cl[j]:7.4f} (lam {lams[j]:.3f})   CCA {c0:7.4f}")
print("all asserts passed")
