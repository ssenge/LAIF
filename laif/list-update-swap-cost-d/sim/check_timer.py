# check_timer.py cert.json ... : exact check (integers only) of the conditions (I), (B), (E) of LARGE_D.md, of phi >= 0 and of phi = 0 at the start. Standard library only.
# Objects: 0 = item 0, 1 = marker of 0, 2 = item 1, 3 = marker of 1. Node k of the age axis: (age j, marker present?).
import sys, json
from itertools import permutations, product

def check(fn):
    c = json.load(open(fn)); N, A, D = c['N'], c['A'], c['D']; Rn, Rd = c['R']; en, ed = c['eps']
    ev = {int(a): p for a, p in c['P'].items()}; T = max(ev)
    assert 0 < A < min(ev) and all(sum(p.values()) == 1000 and min(p.values()) >= 0 for p in ev.values()) and not set(ev[T]) - {'g', 'q'}
    # nodes: every event age is doubled (before / after), except T, which has only "before"
    nodes = []
    for j in range(T + 1):
        nodes.append((j, j > A))
        if j == A or (j in ev and j < T): nodes.append((j, True))
    K = len(nodes); cell = [k for k in range(K - 1) if nodes[k + 1][0] == nodes[k][0] + 1]
    before = [k for k in range(K) if k == K - 1 or nodes[k + 1][0] == nodes[k][0]]
    phi = c['phi']; used = set(); cnt = [0, 0, 0]
    def F(o, u, k0, k1):                       # potential, symmetric under exchange of the two items
        if o[0] >= 2: o, u, k0, k1 = tuple(v ^ 2 for v in o), -u, k1, k0
        s = '%s|%d|%d|%d' % (''.join(map(str, o)), u, k0, k1); used.add(s); return phi[s]
    def configs(k0, k1):                       # all orders with every marker ahead of its item
        ob = [0, 2] + [1] * nodes[k0][1] + [3] * nodes[k1][1]
        return [o for o in permutations(ob) if (1 not in o or o.index(1) < o.index(0)) and (3 not in o or o.index(3) < o.index(2))]
    # (I) interior: every simplex of the Kuhn triangulation in coordinates (u, a0, -a1)
    for k0, k1 in product(cell, cell):
        for o in configs(k0, k1):
            beh = (o.index(0) > o.index(2), o.index(2) > o.index(0))
            for i in range(-N, N):
                for pm in permutations(range(3)):
                    p = [i, k0, k1 + 1]; v = F(o, *p); g = [0, 0, 0]
                    for ax in pm:
                        p[ax] += (1, 1, -1)[ax]; w = F(o, *p); g[ax] = w - v; v = w
                    # request to 0: u+, a0+ ; request to 1: u-, a1+ (i.e. minus both coordinates)
                    assert (g[0] + g[1] + beh[0] * D) * Rd <= Rn * D * (i < 0), (o, i, k0, k1, pm, 0)
                    assert (-g[0] - g[2] + beh[1] * D) * Rd <= Rn * D * (i >= 0), (o, i, k0, k1, pm, 1)
                    cnt[0] += 1
    # (B) faces u = 1 (request to 0) and u = -1 (request to 1); the other age ranges over all nodes
    for k, l in product(cell, range(K)):
        for o in configs(k, l):
            assert F(o, N, k + 1, l) - F(o, N, k, l) + (o.index(0) > o.index(2)) * D <= 0; cnt[1] += 1
        for o in configs(l, k):
            assert F(o, -N, l, k + 1) - F(o, -N, l, k) + (o.index(2) > o.index(0)) * D <= 0; cnt[1] += 1
    # (E) events at the requested item z
    for z in (0, 1):
        me, mk, ot = 2 * z, 2 * z + 1, 2 - 2 * z
        for k, l in product(before, range(K)):
            kk = lambda n: (n, l) if z == 0 else (l, n)
            for o in configs(*kk(k)):
                j = nodes[k][0]; rest = [v for v in o if v != mk]
                front = tuple([mk] + rest)
                acts = [(1000, front, k + 1)] if j == A else []
                if j != A:
                    for name, pr in ev[j].items():
                        if name == 's': acts.append((pr, o, k + 1))
                        if name == 'h': acts.append((pr, front, k + 1))
                        if name == 'g': acts.append((pr, tuple(me if v == mk else v for v in o if v != me), 0))
                        if name == 'q': acts.append((pr, tuple([me] + [v for v in rest if v != me]), 0))
                for u in range(-N, N + 1):
                    s = 0
                    for pr, n, k2 in acts:
                        sw = (n.index(me) > n.index(ot)) != (o.index(me) > o.index(ot))
                        s += pr * (F(n, u, *kk(k2)) * ed + sw * N * (ed + en) * D)
                    assert s <= 1000 * ed * F(o, u, *kk(k)), (o, u, k, l, z); cnt[2] += 1
    assert used == set(phi) and min(phi.values()) >= 0 and F((0, 2), N, 0, 0) == 0
    print(fn, 'OK  N=%d R=%d/%d=%.5f eps=%d/%d values %d, simplices %d, face edges %d, event rows %d, 0 <= Phi <= %.4f' % (N, Rn, Rd, Rn / Rd, en, ed, len(phi), *cnt, max(phi.values()) / D / N)); return c

if __name__ == '__main__':
    cs = [check(f) for f in sys.argv[1:]]
    if len(cs) == 2:
        assert cs[0]['P'] == cs[1]['P'] and cs[0]['N'] == cs[1]['N'] and cs[0]['A'] == cs[1]['A'] and cs[0]['eps'][0] == 0
        r0, r1 = (c['R'][0] / c['R'][1] for c in cs); n, m = cs[1]['eps']
        print('ratio <= %.5f + %.5f/d for d >= %g' % (r0, (r1 - r0) * m / n, m / n))
