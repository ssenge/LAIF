"""Exhaustive case check of the selection rule S(F) of Proposition 3.2 on root paths."""
import itertools
def inS(c, i):                      # is c[i] in S, given its ancestors c[i+1..]
    if i == len(c)-1: return True   # root
    if i+1 == len(c)-1: par_root = True
    else: par_root = False
    if c[i] == 2 and not par_root and c[i+1] == 3 and c[i+2] != 1: return True
    if c[i] == 1 and not par_root and not inS(c, i+1): return True
    return False
worst = 0
for k in range(0, 9):
    for c in itertools.product([1, 2, 3], repeat=k+1):
        if any(a == b for a, b in zip(c, c[1:])): continue
        for i in range(k): assert not (inS(c, i) and inS(c, i+1)), c
        first = next(j for j in range(k+1) if inS(c, j)); worst = max(worst, first)
print('S(F): independent along root paths; max hops to S-ancestor-or-self =', worst); assert worst <= 4
