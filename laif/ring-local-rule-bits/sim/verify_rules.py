"""Exact verification of the label rules of the README (run: python3 verify_rules.py, a few seconds).
A rule is an array f of length q^(2p+1) with values 0/1, indexed by the base-q number of the labels of the 2p+1 consecutive
vertices around a vertex (first label most significant). Its value on a ring with n >= 2p+2 vertices and independent uniform
labels is #{w in [q]^(2p+2): f(w[:2p+1]) != f(w[1:])} / q^(2p+2), as an exact fraction."""
import itertools, os
import numpy as np
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))

def value(f, q, p):
    m = 2 * p + 1
    idx = np.arange(q ** (m + 1), dtype=np.int64)
    return F(int(np.count_nonzero(f[idx // q] != f[idx % q ** m])), q ** (m + 1))

def brute_ring(f, q, p, n):
    """Expected cut fraction on the cycle C_n by enumerating all q^n label assignments (n >= 2p+2)."""
    m = 2 * p + 1
    lab = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)
    out = np.zeros(lab.shape, dtype=np.int8)
    for i in range(n):
        a = np.zeros(len(lab), dtype=np.int64)
        for d in range(-p, p + 1):
            a = a * q + lab[:, (i + d) % n]
        out[:, i] = f[a]
    cut = np.sum(out != np.roll(out, -1, axis=1), axis=1)
    return F(int(cut.sum()), n * len(lab))

EXPECT = {  # (p, q): exact value
    (2, 8): F(13901, 16384),
    (3, 2): F(113, 128), (4, 2): F(465, 512), (5, 2): F(945, 1024),
    (6, 2): F(1911, 2048), (7, 2): F(30777, 32768), (8, 2): F(124017, 131072),
}
for (p, q), v in EXPECT.items():
    f = np.load(os.path.join(HERE, "rules", f"p{p}_q{q}.npy"))
    assert f.shape == (q ** (2 * p + 1),) and set(np.unique(f)) <= {0, 1}
    got = value(f, q, p)
    assert got == v, (p, q, got, v)
    qaoa, odd = F(2 * p + 1, 2 * p + 2), F(2 * p + 2, 2 * p + 3)
    assert qaoa < got < odd
    # odd-cycle bound on the number of cut words: count <= floor(q^(2p+2) * (2p+2)/(2p+3))
    assert got * q ** (2 * p + 2) <= (q ** (2 * p + 2) * (2 * p + 2)) // (2 * p + 3)
    print(f"p={p} q={q}: {got} = {float(got):.6f}  QAOA {float(qaoa):.6f}  odd-cycle bound {float(odd):.6f}")
# one bit is optimal among one-bit rules when the odd-cycle floor equals the count
for p in (2, 4, 5):
    cnt = (2 ** (2 * p + 2) * (2 * p + 2)) // (2 * p + 3)
    print(f"p={p}: odd-cycle floor over one-bit words = {F(cnt, 2 ** (2 * p + 2))}")
assert F((2 ** 10 * 10) // 11, 2 ** 10) == F(465, 512) and F((2 ** 12 * 12) // 13, 2 ** 12) == F(945, 1024)
assert F((2 ** 6 * 6) // 7, 2 ** 6) == F(27, 32)
# the value formula agrees with direct enumeration on the smallest admissible ring C_{2p+2}
f = np.load(os.path.join(HERE, "rules", "p2_q8.npy"))
assert brute_ring(f, 8, 2, 6) == F(13901, 16384)
f = np.load(os.path.join(HERE, "rules", "p3_q2.npy"))
assert brute_ring(f, 2, 3, 8) == F(113, 128) and brute_ring(f, 2, 3, 9) > F(7, 8)
print("all checks passed")
