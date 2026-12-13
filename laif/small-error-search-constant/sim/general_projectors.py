"""General two-projector check: for random complex projectors P, Pi (with and without common vectors) and a random
state psi in range(P), the circuit built from the stripped 2x2 data (one Pi-controlled ancilla reflection R and one
P-controlled ancilla reflection K per phase pair) maps psi (x) a0 to (V+ psi (x) |0> + V- psi (x) |1>)/sqrt2,
V+- = e^{+-i a_m P} e^{+-i b_m Pi} ... e^{+-i a_1 P} e^{+-i b_1 Pi}.
Usage: python general_projectors.py [seed]."""
import sys
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 5
sys.argv = [sys.argv[0], "1", "1", "60"]          # standard_transfer reads its precision from argv
import numpy as np, mpmath as mp
import standard_transfer as T, bothrefl as BR

def proj(B):
    Q, _ = np.linalg.qr(B)
    return Q @ Q.conj().T

def expP(Pr, a):
    return np.eye(len(Pr)) + (np.exp(1j * a) - 1) * Pr

def herm_refl(X):
    """X is a Hermitian unitary other than -I; returns True if it is the identity (zero calls)."""
    assert np.allclose(X, X.conj().T, atol=1e-12) and np.allclose(X @ X, np.eye(2), atol=1e-12)
    assert not np.allclose(X, -np.eye(2), atol=1e-12)   # -I would not be a single controlled call
    return np.allclose(X, np.eye(2), atol=1e-12)

rng = np.random.default_rng(seed)
cplx = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
worst = 0.0
for m in (1, 3, 6, 10):
    al = [mp.mpf(x) for x in rng.uniform(0, 2 * np.pi, m)]; be = [mp.mpf(x) for x in rng.uniform(0, 2 * np.pi, m)]
    Ph = T.phase_state(al, be)
    M = {k: np.column_stack([Ph[k][:, 0], T.cj(Ph[-k][:, 0])]) / T.s2 for k in Ph}
    ops, a0 = BR.strip_both(M, m)
    to_c = lambda X: np.array([[complex(z) for z in row] for row in X])
    ops = [(to_c(K), to_c(R)) for K, R in ops]; a0 = np.array([complex(z) for z in a0])
    assert abs(np.linalg.norm(a0) - 1) < 1e-12
    for case in ("generic", "shared"):
        n = 9
        if case == "generic":
            P, Pi = proj(cplx(n, 3)), proj(cplx(n, 4))
        else:                                        # common vector e0 in both ranges, e1 in range(P) and ker(Pi)
            e = np.eye(n)
            BP = np.column_stack([e[:, 0], e[:, 1], cplx(n) * np.r_[0, 0, np.ones(n - 2)]])
            BPi = np.column_stack([e[:, 0], cplx(n) * np.r_[0, 0, np.ones(n - 2)], cplx(n) * np.r_[0, 0, np.ones(n - 2)]])
            P, Pi = proj(BP), proj(BPi)
        psi = P @ cplx(n); psi /= np.linalg.norm(psi)
        x = np.kron(psi, a0); I2, In = np.eye(2), np.eye(n)
        for K, R in reversed(ops):
            x = (np.kron(In - Pi, I2) + np.kron(Pi, R)) @ x
            x = (np.kron(In - P, I2) + np.kron(P, K.conj().T)) @ x
        vp, vm = psi.copy(), psi.copy()
        for a, b in zip(al, be):
            vp = expP(P, float(a)) @ expP(Pi, float(b)) @ vp
            vm = expP(P, -float(a)) @ expP(Pi, -float(b)) @ vm
        tgt = (np.kron(vp, [1, 0]) + np.kron(vm, [0, 1])) / np.sqrt(2)
        err = np.abs(x - tgt).max(); worst = max(worst, err)
        nq = sum(not herm_refl(R) for K, R in ops), sum(not herm_refl(K) for K, R in ops)
        print(f"m {m:2d} {case:7s}: max error {err:.2e}, Pi-queries {nq[0]}, P-queries {nq[1]}")
        assert err < 1e-9 and max(nq) <= m
print(f"all passed, worst {worst:.2e}")
