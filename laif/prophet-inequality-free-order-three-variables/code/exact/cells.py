"""Root boxes, their deterministic partition into cells, and the shard map.  Exact rationals only."""
from fractions import Fraction as F
from itertools import product
# (chart, part): (lower corner, upper corner, number of equal pieces per coordinate)
ROOTS = [
 ((0, 0), (0, 0, 0, 0, 0, 0, 1), (1, 1, 1, 3, 1, 1, 3),             (4, 4, 4, 4, 4, 2, 2)),   # 4096 cells
 ((0, 1), (0, 0, 0, 0, 0, 0, 3), (1, 1, 1, 3, 1, 1, 3),             (2, 2, 2, 2, 2, 2, 1)),   # 64
 ((1, 0), (0, 0, 0, 0, 0, 0, 1), (F(1, 2), 1, 1, F(1, 3), 1, 1, 3), (2, 2, 2, 2, 2, 2, 2)),   # 128
 ((1, 1), (0, 0, 0, 0, 0, 0, 3), (F(1, 2), 1, 1, F(1, 3), 1, 1, 3), (2, 2, 2, 2, 2, 2, 1)),   # 64
]
CELLS = []
for (cp, L, H, N) in ROOTS:
    for ix in product(*map(range, N)):
        lo = tuple(F(L[i])+(F(H[i])-L[i])*ix[i]/N[i] for i in range(7))
        hi = tuple(F(L[i])+(F(H[i])-L[i])*(ix[i]+1)/N[i] for i in range(7))
        CELLS.append((cp[0], cp[1], lo, hi))
NC = len(CELLS)                      # 4352 = 2^8*17
assert NC == 4352
def shard_cells(i, n):               # 1597 is prime to 4352, so k -> 1597k mod 4352 is a permutation
    return [k for k in range(NC) if (1597*k % NC) % n == i]
