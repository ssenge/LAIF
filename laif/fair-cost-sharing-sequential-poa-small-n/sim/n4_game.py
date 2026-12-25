"""Four-player game of the README (strict version: a unique subgame perfect equilibrium, no ties).
Plain backward induction in exact rational arithmetic; run from this folder: python3 n4_game.py"""
import json, itertools
from fractions import Fraction as F

d = json.load(open('n4_game.json'))
k = d['strategy_counts']
n = len(k)
cost = [F(r['cost']) for r in d['resources']]
masks = [r['strategy_masks'] for r in d['resources']]
S = [[{r for r, m in enumerate(masks) if (m[p] >> j) & 1} for j in range(k[p])] for p in range(n)]


def costs(prof):
    cnt = {}
    for p, j in enumerate(prof):
        for r in S[p][j]:
            cnt[r] = cnt.get(r, 0) + 1
    return [sum(cost[r] / cnt[r] for r in S[p][j]) for p, j in enumerate(prof)], sum(cost[r] for r in cnt)


def solve(prefix):
    """returns (outcome profile, True if every player's best choice is strict at every node of the tree)"""
    p = len(prefix)
    if p == n:
        return tuple(prefix), True
    res = []
    for j in range(k[p]):
        prof, strict = solve(prefix + [j])
        res.append((costs(prof)[0][p], prof, strict))
    m = min(r[0] for r in res)
    best = [r for r in res if r[0] == m]
    return best[0][1], len(best) == 1 and all(r[2] for r in res)


prof, strict = solve([])
opt = min(costs(q)[1] for q in itertools.product(*[range(x) for x in k]))
tot = costs(prof)[1]
print("equilibrium profile", prof, "strict everywhere:", strict, "cost", tot, "OPT", opt, "ratio", tot / opt, float(tot / opt))
assert strict and opt == 1 and tot / opt == F(546334159, 172300000)
print("OK")
