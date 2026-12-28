# Independent checker for lazytree.py (integers only, no code shared with the search). usage: python -I lazyverify.py q P Q file.gz [more files of the same tree]
# Claim checked: there is no matrix D with D(a,b)+D(b,a) = 1 and the triangle constraints such that every pair (j-1,j) of the cycle 0,...,q-1 is mixture-bad at lam = P/Q.
if not __debug__: raise SystemExit('do not use -O: the checks are assert statements')
import sys, json, gzip
q, P, Q = map(int, sys.argv[1:4]); W = 840; sys.setrecursionlimit(100000)
def D(c, a, b, g):                         # add c*D(a,b); variables are D(a,b) with a < b, key 1 is the constant
    assert a != b and 0 <= a < q and 0 <= b < q
    if a < b: g[a, b] = g.get((a, b), 0)+c
    else: g[b, a] = g.get((b, a), 0)-c; g[1] = g.get(1, 0)+c
def answers(d): return 2 if d[0] == 'A' else 1 << sum(1 for k, w in enumerate(d[2]) if w and k != (d[1]-1) % q)
def cuts(path):                            # one record per question M: pair, weights, the known members of U and R in this branch
    C = []
    for d, a in path:
        assert 0 <= a < answers(d)
        if d[0] == 'M':
            _, j, om = d; i = (j-1) % q; assert 0 <= j < q and len(om) == q and min(om) >= 0 and sum(om) == W and om[j] == 0
            U, R = {i}, {j}
            for b, k in enumerate([k for k in range(q) if om[k] and k != i]): (U if a >> b & 1 else R).add(k)
            C.append((i, j, om, U, R))
        else: assert d[0] == 'A'; _, f, z = d; assert 0 <= z < q; _, _, _, U, R = C[f]; assert z not in U | R; (U if a else R).add(z)
    return C
def inequality(tag, C):                    # (strict, form): form >= 0 or > 0 holds in this branch
    g = {}; t = tag[0]
    if t == 'T': _, a, b, c = tag; assert len({a, b, c}) == 3; D(1, a, b, g); D(1, b, c, g); D(-1, a, c, g); return False, g
    if t == 'Y': _, j = tag; assert 1 <= j < q; D(1, j-1, j, g); D(-1, q-1, 0, g); return False, g      # rotation: the step q-1 -> 0 has the smallest loss
    f = tag[1]; i, j, om, U, R = C[f]
    if t == 'u': u = tag[2]; assert u in U; D(1, j, u, g); g['m', f] = -1; return False, g
    if t == 'r': _, _, k, z, y = tag; assert k in U and om[k] and z in (k, i) and y in R; g['r', f, k] = 1; D(-1, z, y, g); return False, g
    assert t == 'b'; g['m', f] = Q*W
    for k in range(q):
        if om[k] and k in U: g['r', f, k] = -P*om[k]
        elif om[k]: assert k in R; D(-P*om[k], i, k, g)
    return True, g
root = {}; leaves = 0
for f in sys.argv[4:]:
    for line in gzip.open(f, 'rt'):
        path, cert = json.loads(line); assert cert[0] != 'open', 'open leaf'; C = cuts(path); tot = {}; strict = False
        for tag, y in cert:
            assert type(y) is int and y > 0; s, g = inequality(tag, C); strict |= s
            for v, c in g.items(): tot[v] = tot.get(v, 0)+y*c
        top = tot.pop(1, 0)+sum(c for c in tot.values() if c > 0)                # all variables lie in [0,1]
        assert top < 0 or top == 0 and strict, 'bad certificate'; leaves += 1; node = root
        for d, a in path:
            key = json.dumps(d); assert 'leaf' not in node and node.setdefault('q', key) == key, 'two different questions at one node'; node['n'] = answers(d); node = node.setdefault('c', {}).setdefault(a, {})
        assert not node, 'leaf is not a leaf'; node['leaf'] = 1
todo = [root]
while todo:
    x = todo.pop()
    if 'leaf' not in x: assert 'c' in x and len(x['c']) == x['n'], 'an answer is missing'; todo += x['c'].values()
print('q = %d, lambda = %d/%d: complete tree, %d leaves, all certificates correct (integers)' % (q, P, Q, leaves))
