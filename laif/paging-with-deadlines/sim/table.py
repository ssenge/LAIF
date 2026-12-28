# Checks closedness, (*) and (**) for every reachable type (up to renaming), every offline state and every choice that the text allows.
import sys
from collections import Counter
from itertools import combinations, product
from alg import *

def states(V, H):
    for X in combinations(sorted(V), 2):
        for st in product(*[('c', 'd') if p in H else ('n',) for p in X]): yield dict(zip(X, st))

def canon(t, V):
    order = sorted(V, key=lambda p: (p != t[1], p != t[2], roles(t, p)))
    return rename(t, {p: i for i, p in enumerate(order)})

def main(k):
    V = fs(range(k + 2)); start = ('D', 0, 1); seen = {start}; todo = [start]; bad = 0; checks = Counter(); slack = Counter(); kinds = Counter()
    while todo:
        t = todo.pop(); H = {t[1], t[2]}; kinds[t[0]] += 1
        if not valid(t, V): bad += 1; print('SIDE CONDITION', k, t)
        for X in states(V, H):                                        # Lemma 3
            for p in X:
                q = next(z for z in X if z != p)
                for z in V - set(X):
                    Y = {q: X[q], z: 'c' if z in H else 'n'}
                    checks['closed'] += 1
                    if lev(t, Y) > lev(t, X) + 1: bad += 1; print('NOT CLOSED', k, t, X, Y)
        for e in sorted(H):
            opts = list(steps(t, e, V))
            if not opts: bad += 1; print('NO MOVE', k, t, e)
            for nt, sw, dB in opts:
                sl = phi(t, k) + (2 * k + 1) * dB - 2 * len(sw) - phi(nt, k)
                slack[sl] += 1
                if sl < 0: bad += 1; print('POTENTIAL', k, t, e, nt, sl)
                for X in states(V, H):
                    if X.get(e) == 'd': continue
                    H2, X2 = online(H, X, sw)
                    checks['step'] += 1
                    if H2 != {nt[1], nt[2]}: bad += 1; print('HOLES', k, t, e, nt)
                    elif lev(t, X) < lev(nt, X2) + dB: bad += 1; print('STAR', k, t, e, nt, X, X2)
                c = canon(nt, V)
                if c not in seen: seen.add(c); todo.append(c)
    print('k', k, 'types', len(seen), dict(kinds), 'checks', dict(checks), 'slack', dict(slack), 'violations', bad, flush=True)

if __name__ == '__main__':
    for k in range(2, int(sys.argv[1]) + 1): main(k)
