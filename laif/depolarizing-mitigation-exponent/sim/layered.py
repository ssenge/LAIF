"""L noise layers with random Clifford layers V_l between them, stabilizer input rho on m qubits:
eigenvalues of D^-1 Ad_{V_{L-1}} ... D^-1 (rho) are 2^-m FWHT_c[ prod_l q^{-w(g_c^{(l)})} ], g^{(l)} = image of g_c under V_1..V_{l-1}.
Per qubit-layer rate (norm q^{mL})^{1/(mL)} against q gamma = 1 + eps/2. Check against dense simulation for m = 3, L = 2."""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
from randstab import random_gens, fwht, symp
def group(G, m):
    E = np.zeros((1, 2 * m), dtype=np.int64)
    for i in range(m): E = np.concatenate([E, (E + G[i]) % 2])
    return E
def rand_transvections(m, rng, k=None):
    return [h for h in (rng.integers(0, 2, 2 * m) for _ in range(k or 6 * m * m)) if h.any()]
def apply(E, hs, m):
    E = E.copy()
    for h in hs:
        s = (E[:, :m] @ h[m:] + E[:, m:] @ h[:m]) % 2
        E = (E + np.outer(s, h)) % 2
    return E
def norm_layers(G, m, eps, L, rng):
    q = 1 - eps; E = group(G, m); tot = np.zeros(len(E))
    for l in range(L):
        tot += ((E[:, :m] | E[:, m:]) > 0).sum(1)
        E = apply(E, rand_transvections(m, rng), m)
    return np.abs(fwht(q ** (-tot)) / 2 ** m).sum()
def dense_check(rng):
    """m = 3, L = 2: dense D^-1 Ad_V D^-1 on the stabilizer state equals the formula (V the Clifford of the transvections)"""
    from spread2 import inv
    m, eps = 3, 0.2; G = random_gens(m, rng)
    P = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])]
    def pauli(v):
        M = np.eye(1)
        for i in range(m): M = np.kron(M, P[{(0, 0): 0, (1, 0): 1, (1, 1): 2, (0, 1): 3}[(v[i], v[m + i])]])
        return M
    rho = np.eye(2 ** m) / 2 ** m
    for g in G: rho = rho @ (np.eye(2 ** m) + pauli(g))
    rho = rho / np.trace(rho)          # a stabilizer state (signs of the generators do not change the norms)
    Y = inv(rho, m, eps)
    hs = rand_transvections(m, rng)
    U = np.eye(2 ** m, dtype=complex)
    for h in hs:                       # exp(i pi/4 P_h) is a Clifford acting on Paulis as the transvection by h
        U = ((np.eye(2 ** m) + 1j * pauli(h)) / np.sqrt(2)) @ U
    Y2 = inv(U @ Y @ U.conj().T, m, eps)
    dense = np.abs(np.linalg.eigvalsh((Y2 + Y2.conj().T) / 2)).sum()
    q = 1 - eps; E = group(G, m); tot = ((E[:, :m] | E[:, m:]) > 0).sum(1) + 0.0
    E2 = apply(E, hs, m); tot += ((E2[:, :m] | E2[:, m:]) > 0).sum(1)
    form = np.abs(fwht(q ** (-tot)) / 2 ** m).sum()
    one = np.abs(np.linalg.eigvalsh(Y)).sum(); one_f = np.abs(fwht(q ** (-((E[:, :m] | E[:, m:]) > 0).sum(1).astype(float))) / 2 ** m).sum()
    assert abs(one - one_f) < 1e-9, (one, one_f)
    assert abs(dense - form) < 1e-9, (dense, form)
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    dense_check(rng); print("dense check ok", flush=True)
    tries = int(sys.argv[1])
    if tries == 0: sys.exit()
    for eps in (0.02, 0.05, 0.1, 0.3):
        pe = 3 * eps / (2 * (2 + eps)); H = -(1 - pe) * np.log2(1 - pe) - pe * np.log2(pe / 3)
        for L in (1, 2, 3):
            out = []
            for m in (8, 12, 16):
                best = max(norm_layers(random_gens(m, rng), m, eps, L, rng) for _ in range(tries))
                out.append(f"m{m} {(best * (1 - eps) ** (m * L)) ** (1 / (m * L)):.5f}")
            print(f"eps={eps} L={L} L*H={L * H:.3f} target {1 + eps / 2:.5f} | " + " ".join(out), flush=True)
