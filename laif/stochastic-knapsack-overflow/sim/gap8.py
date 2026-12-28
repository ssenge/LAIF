"""Exact fractions: an eight-item instance (sizes in 24ths of the capacity, all data in thousandths) with adaptivity gap above 2.211."""
import os
from fractions import Fraction as F
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "exact_gap.py")).read().split("\ninst = ")[0]
exec(src)                                   # adapt, alg, phi1: the exact programs used for the six-item instance
G = 24
DATA = [(274, {2: 711, 22: 289}), (409, {1: 609, 24: 391}), (409, {1: 609, 24: 391}), (416, {0: 351, 1: 254, 24: 395}),
        (271, {6: 716, 15: 284}), (274, {1: 714, 23: 286}), (274, {3: 713, 19: 287}), (271, {10: 1000})]
assert all(sum(d.values()) == 1000 for _, d in DATA)
inst = [(F(v, 1000), {s: F(p, 1000) for s, p in d.items()}) for v, d in DATA]
a, b, ph = adapt(inst, G), alg(inst, G), phi1(inst, G)
print("ADAPT =", a, "= %.6f" % a); print("ALG =", b, "= %.6f" % b); print("ratio =", a / b, "= %.6f" % (a / b)); print("Phi(1) = %.6f" % ph)
print("best sets:", [m for m in range(1, 256) if alg([inst[i] for i in range(8) if m >> i & 1], G) == b and
      not any(alg([inst[i] for i in range(8) if m >> i & 1 and i != j], G) == b for j in range(8) if m >> j & 1 and m != 1 << j)])
assert a / b > F(2211, 1000) and a / b < F(4207, 1000)
print("all checks passed")
