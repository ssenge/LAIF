"""Exact (d+1)-query circuit (ancilla dim 3) for P_d = R_d...R_1, R_k = cos t_k + i sin t_k X_{s_k}, s_k != s_{k+1}.
Also checks the lower-bound degree facts deg(x_j P) >= d (j=0..N) in the free algebra. Self-test with asserts."""
import numpy as np, sys
from alg import mul, deg, red
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)

def rand_refl(n):
    Q, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return Q @ np.diag(rng.choice([1., -1.], n)).astype(complex) @ Q.conj().T

def build(s, th):
    """s[1..d], th[1..d] (lists, index 0 unused). Returns (U list U_0..U_{d+1}, sigma list sigma_1..sigma_{d+1})."""
    d = len(s) - 1; e = np.eye(3, dtype=complex)
    U = [None] * (d + 2); sig = [None] * (d + 2)
    a = e[0] / 2 ** .5; b = e[1] / 2 ** .5          # a_d, b_d
    sig[d + 1] = (0, s[d], s[d])
    v = a + b; U[d + 1] = np.array([v.conj(), (e[0] - e[1]) / 2 ** .5, e[2]])  # first row v^*, U v = e_0
    assert np.allclose(U[d + 1] @ U[d + 1].conj().T, np.eye(3))
    for k in range(d, 0, -1):
        c, sn = np.cos(th[k]), np.sin(th[k])
        g0 = c * a + 1j * sn * b; g1 = 1j * sn * a + c * b
        assert abs(np.vdot(g0, g1)) < 1e-12 and abs(np.linalg.norm(g0) ** 2 - .5) < 1e-12 and abs(np.linalg.norm(g1) ** 2 - .5) < 1e-12
        u0, u1 = g0 / np.linalg.norm(g0), g1 / np.linalg.norm(g1)
        w = e[2] - u0 * np.vdot(u0, e[2]) - u1 * np.vdot(u1, e[2])
        if np.linalg.norm(w) < 1e-8: w = e[0] - u0 * np.vdot(u0, e[0]) - u1 * np.vdot(u1, e[0])
        u2 = w / np.linalg.norm(w)
        Ud = np.outer(e[1], u1.conj()) + np.outer(e[2], u0.conj()) + np.outer(e[0], u2.conj())  # = U_k^dagger
        U[k] = Ud.conj().T
        sig[k] = (0, s[k], s[k - 1] if k > 1 else 0)
        nrm = 2 ** -.5
        if k > 1: a, b = nrm * e[1], nrm * e[2]     # a_{k-1} = h e_1, b_{k-1} = g e_2  (phases absorbed in next step's U)
        else: a0 = nrm * (e[1] + e[2])              # F_0 (phases: see run)
    return U, sig

def circuit_block(s, th, Xs):
    """Forward simulation: <0| U_{d+1} D_{d+1} ... U_1 D_1 U_0 |0> on C^3 (x) C^n; returns n x n block and #queries."""
    d = len(s) - 1; n = Xs[0].shape[0]; U, sig = build(s, th)
    a0 = 2 ** -.5 * np.array([0, 1, 1], complex)
    Q, _ = np.linalg.qr(np.array([a0, [1, 0, 0], [0, 1, -1]], complex).T)   # any unitary; fix first column to a0 below
    U0 = np.column_stack([a0, np.array([1, 0, 0], complex), np.array([0, 1, -1], complex) / 2 ** .5])
    assert np.allclose(U0.conj().T @ U0, np.eye(3))
    Xl = [np.eye(n, dtype=complex)] + list(Xs)   # letter 0 = identity
    S = np.kron(U0, np.eye(n)) @ np.kron(np.array([[1], [0], [0]], complex), np.eye(n))   # (3n x n): U_0 |0> (x) I
    for t_ in range(1, d + 2):
        D = np.zeros((3 * n, 3 * n), complex)
        for c in range(3): D[c * n:(c + 1) * n, c * n:(c + 1) * n] = Xl[sig[t_][c]]
        S = np.kron(U[t_], np.eye(n)) @ D @ S
    return S[:n], d + 1

def target(s, th, Xs):
    n = Xs[0].shape[0]; P = np.eye(n, dtype=complex)
    for k in range(1, len(s)):
        P = (np.cos(th[k]) * np.eye(n) + 1j * np.sin(th[k]) * Xs[s[k] - 1]) @ P
    return P

def poly(s, th):
    P = {(): 1.0}
    for k in range(1, len(s)): P = mul({(): np.cos(th[k]), (s[k],): 1j * np.sin(th[k])}, P)
    return P

if __name__ == '__main__':
    worst = 0
    for trial in range(60):
        N = int(rng.integers(2, 5)); d = int(rng.integers(1, 9)); n = 4
        s = [0]
        for k in range(d): s.append(int(rng.choice([j for j in range(1, N + 1) if j != s[-1]])) if k else int(rng.integers(1, N + 1)))
        th = [0] + list(rng.uniform(0.1, 1.4, d))
        Xs = [rand_refl(n) for _ in range(N)]
        B, q = circuit_block(s, th, Xs); err = np.abs(B - target(s, th, Xs)).max(); worst = max(worst, err)
        assert q == d + 1 and err < 1e-10, (s, th, err)
        # lower-bound degree facts: deg P = d, deg(x_j P) >= d for j = 0..N
        P = poly(s, th); assert deg(P) == d
        for j in range(0, N + 1):
            xP = mul({(j,): 1.0} if j else {(): 1.0}, P); assert deg(xP) >= d, (s, j)
    print('OK: exact (d+1)-query m=3 circuits for 60 random rotation products, worst block error %.2e; deg(x_j P)>=d verified' % worst)
