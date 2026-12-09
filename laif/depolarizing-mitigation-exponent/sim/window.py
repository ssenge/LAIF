"""Lower bound in the depth window: blocks of k identity layers act as one depolarizing layer with eps_k = 1 - q^k;
random Clifford layers between blocks (Theorem 3 with block-dependent noise) need sum_b H(eps_{k_b}) < 1 and give
per-qubit rate prod_b gamma(eps_{k_b}). DP over partitions of L; rates per qubit-layer times q."""
import numpy as np, sys
def H(e):
    p = 3 * e / (2 * (2 + e)); return -(1 - p) * np.log2(1 - p) - p * np.log2(p / 3) if p > 0 else 0.0
def run(eps, Lmax, U=20000):
    q = 1 - eps
    k = np.arange(1, Lmax + 1); ek = 1 - q ** k
    hk = np.array([H(e) for e in ek]); gk = np.log((1 + ek / 2) / q ** k)       # log gamma of block
    cost = np.ceil(hk * U).astype(int)                                              # budget units, strict < 1 -> <= U-1
    NEG = -1e18; f = np.full((Lmax + 1, U), NEG); f[0, :] = 0.0
    for L in range(1, Lmax + 1):
        for kk in range(1, L + 1):
            c = cost[kk - 1]
            if c >= U: continue
            cand = np.full(U, NEG); cand[c:] = f[L - kk, :U - c] + gk[kk - 1]
            f[L] = np.maximum(f[L], cand)
    out = {}
    for L in range(1, Lmax + 1):
        lb = f[L, U - 1]
        out[L] = (np.exp(lb / L) * q if lb > NEG / 2 else 1.0, min(1 + eps / 2, 2 ** (1 / (2 * L))))
    return out
if __name__ == "__main__":
    eps = float(sys.argv[1]); Lmax = int(sys.argv[2])
    o = run(eps, Lmax)
    assert abs(o[1][0] - (1 + eps / 2)) < 1e-12
    for L in sorted(o):
        if L <= 3 or L % 5 == 0 or o[L][0] < 1 + eps / 2 - 1e-12 and o[L - 1][0] >= 1 + eps / 2 - 1e-12:
            print(L, f"lower {o[L][0]:.6f}  upper {o[L][1]:.6f}  gamma*q {1 + eps / 2:.6f}")
