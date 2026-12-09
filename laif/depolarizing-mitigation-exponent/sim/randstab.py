"""Random stabilizer states (random symplectic transvections applied to Z basis): per-qubit rate of ||(D^-1)^{(x)m} rho||_1 q
via eigenvalues lambda_s = 2^-m sum_c q^-|g_c| (-1)^{s.c} (fast Walsh-Hadamard over the 2^m group elements)."""
import os, sys
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[v] = "1"
import numpy as np
def symp(a, b, m): return (a[:m] @ b[m:] + a[m:] @ b[:m]) % 2
def random_gens(m, rng, steps=None):
    G = np.zeros((m, 2 * m), dtype=np.int64); G[np.arange(m), m + np.arange(m)] = 1   # Z_i
    for _ in range(steps or 6 * m * m):
        h = rng.integers(0, 2, 2 * m)
        if not h.any(): continue
        for i in range(m):
            if symp(G[i], h, m): G[i] = (G[i] + h) % 2       # transvection x -> x + <x,h> h
    return G
def weights(G, m):
    """weights of all 2^m group elements, index c in binary (Gray-free enumeration by XOR doubling)"""
    E = np.zeros((1, 2 * m), dtype=np.uint8)
    for i in range(m): E = np.concatenate([E, E ^ G[i].astype(np.uint8)])
    return ((E[:, :m] | E[:, m:]) > 0).sum(1)
def fwht(a):
    a = a.copy(); h = 1
    while h < len(a):
        a = a.reshape(-1, 2, h); a = np.concatenate([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], axis=1).reshape(-1) if False else np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], 1).reshape(-1); h *= 2
    return a
def rate(G, m, eps):
    q = 1 - eps; lam = fwht(q ** (-weights(G, m).astype(float))) / 2 ** m
    return (np.abs(lam).sum() * q ** m) ** (1 / m)
if __name__ == "__main__":
    rng = np.random.default_rng(0)
    # self-check against the direct formula of stab.py on Bell and hexacode-size random states
    from stab import norm, gens_from
    for G, m in [(gens_from(["XX", "ZZ"]), 2)] + [(random_gens(k, rng), k) for k in (3, 5, 6)]:
        for eps in (0.1, 0.3):
            assert abs(rate(G, m, eps) - (norm(G, 1 - eps) * (1 - eps) ** m) ** (1 / m)) < 1e-9
    print("self-check ok", flush=True)
    for eps in (0.05, 0.1, 0.2, 0.3):
        out = []
        for m in (6, 8, 10, 12, 14, 16):
            out.append(f"m{m} {max(rate(random_gens(m, rng), m, eps) for _ in range(int(sys.argv[1]))):.5f}")
        print(f"eps={eps} PEC {1 + eps / 2:.5f} Bell {np.sqrt((3 - (1 - eps) ** 2) / 2):.5f} | " + " ".join(out), flush=True)
