"""Per-qubit rate of ||(D^{-1})^{(x)m} sigma||_1 for stabilizer states sigma (rate = norm^{1/m} * q), q = 1 - eps.
Stabilizer group elements as (x|z) bit vectors; D^{-1} sigma = 2^-m sum_g q^{-|g|} g, eigenvalue on syndrome s: 2^-m sum_g q^{-|g|} (-1)^{s.g}."""
import numpy as np, itertools, sys
def group(gens):
    m = gens.shape[1] // 2; G = []
    for c in itertools.product((0, 1), repeat=len(gens)):
        G.append(np.array(c) @ gens % 2)
    return np.array(G)
def norm(gens, q):
    m = gens.shape[1] // 2; G = group(gens); w = ((G[:, :m] | G[:, m:]) > 0).sum(1)
    C = np.array(list(itertools.product((0, 1), repeat=len(gens))))       # coefficient vectors c, g = c.gens
    # sign of g on syndrome s: (-1)^{s.c} (generators' eigenvalue signs flip); phases of products ignored (only |lambda| via real sign choice)
    lam = ((-1.0) ** (C @ C.T % 2)) @ (q ** (-w.astype(float))) / 2 ** m
    return np.abs(lam).sum()
def gens_from(stabs):
    m = len(stabs[0]); out = []
    for s in stabs:
        x = [1 if c in "XY" else 0 for c in s]; z = [1 if c in "ZY" else 0 for c in s]; out.append(x + z)
    return np.array(out)
def ring_cluster(m): return gens_from(["".join("X" if j == i else ("Z" if (j - i) % m in (1, m - 1) else "I") for j in range(m)) for i in range(m)])
def line_cluster(m): return gens_from(["".join("X" if j == i else ("Z" if abs(j - i) == 1 else "I") for j in range(m)) for i in range(m)])
def ghz(m): return gens_from(["X" * m] + ["".join("Z" if j in (i, i + 1) else "I" for j in range(m)) for i in range(m - 1)])
code5 = gens_from(["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ", "ZZZZZ"])
if __name__ == "__main__":
    for eps in (0.1, 0.3):
        q = 1 - eps; print(f"eps={eps}: Bell {np.sqrt((3 - q * q) / 2):.4f} PEC {1 + eps / 2:.4f}")
        cands = [("bell", gens_from(["XX", "ZZ"])), ("code5", code5)] + [(f"ghz{m}", ghz(m)) for m in (3, 4, 6, 8)] + \
                [(f"ring{m}", ring_cluster(m)) for m in (3, 4, 5, 6, 8, 10)] + [(f"line{m}", line_cluster(m)) for m in (4, 6, 8, 10)]
        for name, g in cands:
            m = g.shape[1] // 2; print(f"  {name}: rate {norm(g, q) ** (1 / m) * q:.4f}")
