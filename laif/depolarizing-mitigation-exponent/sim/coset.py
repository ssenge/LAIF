"""Check ||D^-1 rho||_1 = gamma^m sum_s |sum_{E in s} p(E)(-1)^|E||  >=  gamma^m (2 P_ML - 1) on random stabilizer states, by full enumeration of Paulis."""
import numpy as np, itertools
from randstab import random_gens, rate
def check(m, eps, rng):
    q = 1 - eps; gam = (1 + eps / 2) / q; perr = 3 * eps / (2 * (2 + eps))
    G = random_gens(m, rng)
    P = np.array(list(itertools.product((0, 1), repeat=2 * m)), dtype=np.int64)      # (x|z)
    w = ((P[:, :m] | P[:, m:]) > 0).sum(1)
    p = (1 - perr) ** (m - w) * (perr / 3) ** w
    syn = ((P[:, :m] @ G[:, m:].T + P[:, m:] @ G[:, :m].T) % 2) @ (1 << np.arange(m))
    B = np.zeros(2 ** m); mx = np.zeros(2 ** m)
    np.add.at(B, syn, p * (-1.0) ** w); np.maximum.at(mx, syn, p)
    lhs = np.abs(B).sum(); pml = mx.sum()
    direct = rate(G, m, eps) ** m / q ** m / gam ** m                 # ||D^-1 rho||_1 / gamma^m
    assert abs(lhs - direct) < 1e-9 * max(1, direct), (lhs, direct)
    assert lhs >= 2 * pml - 1 - 1e-12
    return lhs, 2 * pml - 1
if __name__ == "__main__":
    rng = np.random.default_rng(3)
    for m in (4, 6, 8):
        for eps in (0.05, 0.1, 0.3):
            r = [check(m, eps, rng) for _ in range(3)]
            print(m, eps, "ratio ||.||/gamma^m, 2P_ML-1:", [(round(a, 4), round(b, 4)) for a, b in r], flush=True)
    from scipy.optimize import brentq
    H = lambda p: -(1 - p) * np.log2(1 - p) - p * np.log2(p / 3)
    pst = brentq(lambda p: H(p) - 1, 0.01, 0.5); est = brentq(lambda e: 3 * e / (2 * (2 + e)) - pst, 0.01, 1)
    print(f"hashing p* = {pst:.6f}, eps* = {est:.6f}")
