"""Checks for the closed-loop bounds: exact matrices, pointwise derivative bounds, Routh conditions."""
import numpy as np
from numpy.linalg import eigvalsh, eigvals, norm, solve
from numpy.polynomial import legendre
from scipy.linalg import expm
from scipy.optimize import brentq, linprog

rng = np.random.default_rng(0)
ETA, KP, KD = .5, 100., 200.


def lyap(A, Q):
    """P with A'P + PA = -Q."""
    n = len(A); I = np.eye(n)
    P = solve(np.kron(A.T, I) + np.kron(I, A.T), -Q.ravel()).reshape(n, n)
    return (P + P.T) / 2


def qp(A, B, Q, R, umax, Np=20, N=6, dt=.1, points=12):
    """Condensed QP of [1], eqs. (5)-(16), reference 0: min M'HM/2 + (Fx)'M, CM <= b."""
    n, m = B.shape
    Z = expm(np.block([[A, B], [np.zeros((m, n + m))]]) * dt); Ad, Bd = Z[:n, :n], Z[:n, n:]
    basis = lambda t: np.kron(legendre.legvander(np.array([2 * t - 1.]), N - 1), np.eye(m))
    X, Y, H, F = np.eye(n), np.zeros((n, N * m)), np.zeros((N * m, N * m)), np.zeros((N * m, n))
    for k in range(Np):
        p = basis(k / (Np - 1)); H += 2 * dt * p.T @ R @ p
        X, Y = Ad @ X, Ad @ Y + Bd @ p
        H += 2 * dt * Y.T @ Q @ Y; F += 2 * dt * Y.T @ Q @ X
    C = np.vstack([basis(t) for t in np.linspace(0, 1, points)]); C = np.vstack([C, -C])
    w, V = np.linalg.eigh(H); D = V @ np.diag(w ** -.5) @ V.T
    return H, F, C, umax * np.ones(len(C)), norm(C @ D, axis=1), basis(0.), D


class Loop:
    """Y = -H^{-1}F (Corollary A) or Y = 0 (Corollary B)."""
    def __init__(s, A, B, Q, R, umax, Q0, zeroY=False):
        s.A, s.B, s.Q0 = A, B, Q0
        s.H, s.F, s.C, s.b, s.rho, s.E, s.D = qp(A, B, Q, R, umax)
        s.Hh = np.linalg.inv(s.D); s.Fh = s.D @ s.F; s.Bh = B @ s.E @ s.D
        s.Yh = np.zeros_like(s.Fh) if zeroY else -s.Fh; s.Y = s.D @ s.Yh
        s.AY = A + s.Bh @ s.Yh; assert eigvals(s.AY).real.max() < 0
        s.P = lyap(s.AY, Q0)
        if not zeroY:
            T = np.diag(np.diag(Q0) ** -.5); G = s.Fh @ s.Bh
            s.p, s.a = norm(T @ s.P @ s.Bh, 2), norm(s.Fh @ s.AY @ T, 2)
            s.kstar = max(0, eigvalsh((G + G.T) / 2)[-1]) + 2 * s.p * s.a
            CY = s.C @ s.Y
            s.r = min(((1 - ETA) * bi) ** 2 / (c @ solve(s.P, c)) for bi, c in zip(s.b, CY))

    def nu(s, w, kp):
        X = s.P @ s.Bh - w * (s.Yh + s.Fh).T - w / kp * s.AY.T @ s.Yh.T; G = s.Yh @ s.Bh
        return eigvalsh(np.block([[s.Q0, -X], [-X.T, 2 * w * np.eye(len(s.H)) + w / kp * (G + G.T)]]))[0]

    def omega(s, w, kp, kd, e):
        """e = sigma * Delta, no decoding error of the applied input."""
        nu, g = s.nu(w, kp), w / kp * e; k = kd / s.rho
        return 4 * max(eigvalsh(s.P)[-1], w / kp) * g * g / nu ** 2 + 4 * g ** 4 / (nu ** 2 * w * ETA ** 2) * max(1 / (k * s.b ** 2))

    def derivative(s, w, kp, kd, x, M, lam, ew, el):
        """W' from the raw equations, and the bound (*) of the proof."""
        k = kd / s.rho; v = k * (s.C @ M - s.b) + el; ld = np.where((lam > 0) | (v > 0), v, 0)
        xd = s.A @ x + s.B @ (s.E @ M); Md = -kp * s.D @ s.D @ (s.H @ M + s.F @ x + s.C.T @ lam) + s.D @ ew
        e = M - s.Y @ x; xi = np.r_[x, s.Hh @ e]
        W = 2 * x @ s.P @ xd + 2 * w / kp * e @ s.H @ (Md - s.Y @ xd) + 2 * w * (lam / k) @ ld
        return W, -s.nu(w, kp) * xi @ xi + 2 * w / kp * norm(ew) * norm(xi) - w * ETA * s.b @ lam


def below(W, bd):
    assert W <= bd + 1e-7 * (1 + abs(W) + abs(bd)), (W, bd)


As, Bs = np.array([[0, 1.], [-1, -.4]]), np.array([[0], [1.]])
J, Jz, l, Kf, Kt = .0552, .110, .197, .1188, .0036
Ah = np.zeros((6, 6)); Ah[:3, 3:] = np.eye(3); Bv = np.zeros((6, 4))
Bv[3] = np.array([0, 0, -1, 1]) * l * Kf / J; Bv[4] = np.array([1, -1, 0, 0]) * l * Kf / J; Bv[5] = np.array([-1, -1, 1, 1]) * Kt / Jz
plants = {"spring": Loop(As, Bs, np.diag([50., 1]), .2 * np.eye(1), 1.5, np.diag([10., 1])),
          "hover": Loop(Ah, Bv, np.diag([50., 50, 400, 1, 1, 1]), .2 * np.eye(4), 3., np.diag([2., 2, 2, 1, 1, 1]))}

for name, s in plants.items():
    w = s.p * KP / s.a if KP > s.kstar else max(np.logspace(-1, 5, 300), key=lambda w: s.nu(w, KP))
    nu = s.nu(w, KP); assert nu > 0
    top = brentq(lambda e: s.omega(w, KP, KD, e) - s.r, 1e-6, 1e3)
    S = max(-linprog(-row, A_ub=s.C @ s.D, b_ub=s.b, bounds=(None, None)).fun for row in np.eye(len(s.H)))
    ax = np.sqrt(s.r / eigvalsh(s.P + w / KP * s.Fh.T @ s.Fh))
    Delta = top / S; assert (Delta <= ETA * KD / s.rho * s.b / 2).all()
    print(f"{name}: speed bound {s.kstar:.2f}, nu at kp=100 {nu:.3f}, r {s.r:.5f}, half axes {ax.min():.3f} to {ax.max():.3f}, largest Delta {Delta:.3f}")
    cut = 0
    for _ in range(3000):
        x = rng.normal(size=len(s.A)); x *= np.sqrt(s.r * rng.random() / (x @ s.P @ x))
        M = s.Y @ x + s.D @ rng.normal(size=len(s.H)) * 10 ** rng.uniform(-3, 1)
        lam = np.maximum(0, rng.normal(size=len(s.b))) * 10 ** rng.uniform(-3, 1)
        ew = rng.normal(size=len(s.H)); ew *= 10 ** rng.uniform(-3, 1) / norm(ew)
        el = rng.uniform(-1, 1, len(s.b)) * ETA * KD / s.rho * s.b / 2
        cut += (s.C @ M > s.b).any(); below(*s.derivative(w, KP, KD, x, M, lam, ew, el))
    assert cut > 300

# Corollary A on random stable loops, just above the speed bound
for _ in range(60):
    n = rng.integers(1, 4); A = rng.normal(size=(n, n)); A -= (eigvals(A).real.max() + rng.uniform(.1, 1)) * np.eye(n)
    try: s = Loop(A, rng.normal(size=(n, 1)), np.eye(n) * 10 ** rng.uniform(-1, 1), np.eye(1), 1., np.eye(n))
    except AssertionError: continue
    kp = s.kstar * 1.001; assert s.nu(s.p * kp / s.a, kp) > 0

# exact intervals of instability of the loop without active constraints
def unstable(s, kp):
    K = -s.E @ s.D @ s.Fh
    return eigvals(np.block([[s.A, s.B], [kp * K, -kp * np.eye(len(K))]])).real.max() > 1e-9
s = plants["spring"]; k1, k2 = (s.E @ s.D @ s.Fh)[0]
lo, hi = np.sort(np.roots([.4 + k2, .16 + .4 * k2 - k1, .4]))   # Routh condition
print(f"spring unstable for {lo:.4f} < kp < {hi:.3f}")
for f in (1.01, 1.5, 5, 20): assert unstable(s, lo * f) and not unstable(s, lo / f) and unstable(s, hi / f) and not unstable(s, hi * f)
s = plants["hover"]; g = s.B @ s.E @ s.D @ s.Fh; g1, g2 = np.diag(g[3:, :3]), np.diag(g[3:, 3:]); t = max(g1 / g2)
print(f"hover unstable for 0 < kp < {t:.3f}")
for f in (1.01, 2, 20, 500): assert unstable(s, t / f) and not unstable(s, t * f)

# Corollary B: weak state weight
def freq(s): return max(-eigvalsh((lambda q: (q + q.conj().T) / 2)(s.Fh @ solve(1j * w * np.eye(len(s.A)) - s.A, s.Bh)))[0] for w in np.r_[0, np.logspace(-3, 3, 2000)])
s = Loop(As, Bs, .05 * np.eye(2), .2 * np.eye(1), 1.5, np.eye(2), zeroY=True)
q = freq(s); w = max(np.logspace(-2, 4, 300), key=lambda w: s.nu(w, 1.)); assert q < 1 and s.nu(w, 1.) > 0
print(f"weak weight: frequency quantity {q:.3f}; with the weights of [1]: {freq(plants['spring']):.1f}")
for _ in range(3000):
    kp, kd = 10 ** rng.uniform(-3, 3, 2); x = rng.normal(size=2) * 10 ** rng.uniform(-2, 3)
    M = s.D @ rng.normal(size=6) * 10 ** rng.uniform(-2, 3); lam = np.maximum(0, rng.normal(size=24)) * 10 ** rng.uniform(-2, 3)
    ew = rng.normal(size=6) * 10 ** rng.uniform(-3, 1); el = rng.uniform(-1, 1, 24) * ETA * kd / s.rho * s.b / 2
    W, bd = s.derivative(w, kp, kd, x, M, lam, ew, el)
    assert W <= bd + 1e-8 * (abs(bd) + 2 * w * abs(lam @ s.C @ M) + 1)

# the condition on the dual error cannot be dropped: e = 2 k b on paired bounds
lam, M, x, k = np.zeros(24), np.zeros(6), np.zeros(2), .1 / s.rho
for _ in range(2000):
    lam = lam + 1e-2 * (k * (s.C @ M - s.b) + 2 * k * s.b)
    M = M - 1e-2 * s.D @ s.D @ (s.H @ M + s.F @ x + s.C.T @ lam)
assert norm(M) < 1e-9 and np.allclose(lam, 20 * k * s.b)
print("ALL CHECKS PASSED")
