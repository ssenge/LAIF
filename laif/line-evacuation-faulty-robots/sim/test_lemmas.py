"""Random test of Lemmas 3-7, inequality (5) and Lemma 1 of PROOF.md.  Usage: python3 test_lemmas.py SEED SECONDS
Support only, not part of the proof. Case (a0) without (a1) of Lemma 6 did not occur in the samples (the counter "a0" stays empty).
Paths are lists of vertices (t, X); the set N is computed exactly (as intervals) from the definition."""
import bisect, math, random, sys, time
E = 1e-9
class Robot:
    def __init__(s, pts):                     # turning points, the last one very far
        s.t, s.x = [0.0], [0.0]
        for p in pts:
            if p != s.x[-1]: s.t.append(s.t[-1]+abs(p-s.x[-1])); s.x.append(p)
        s.R = {e: [(t-e*x)/2 for t, x in zip(s.t, s.x)] for e in (1, -1)}
        s.rec = {}
        for e in (1, -1):                     # pieces (lo, hi, clock) of first visits
            m, L = 0.0, []
            for k in range(1, len(s.t)):
                if e*s.x[k] > m: L.append((m, e*s.x[k], s.R[e][k])); m = e*s.x[k]
            s.rec[e] = L
        s.his = {e: [q[1] for q in s.rec[e]] for e in (1, -1)}
    def r(s, e, y):                           # clock of the first visit of e*y
        i = bisect.bisect_left(s.his[e], y); return s.rec[e][i][2] if i < len(s.rec[e]) else math.inf
    def rp(s, e, y):                          # right limit
        i = bisect.bisect_right(s.his[e], y); return s.rec[e][i][2] if i < len(s.rec[e]) else math.inf
    def last(s, e, c):                        # sup{t : R_e(t) <= c}
        i = bisect.bisect_right(s.R[e], c)-1
        return math.inf if i == len(s.t)-1 else s.t[i]+(c-s.R[e][i])
    def N(s, mu, top):
        bad, cut = [], {1.0, top}
        for e in (1, -1):
            for lo, hi, c in s.rec[e]:
                cut |= {lo, hi, c/mu}
                if hi >= 1 and c > mu*max(lo, 1.0):     # late just above m
                    m = max(lo, 1.0); k = (s.last(e, mu*m)-m)/(2*mu); bad.append((k, m)); cut |= {k, m}
        cut = sorted(c for c in cut if 1 <= c <= top); out = []
        for u, v in zip(cut, cut[1:]):
            if v-u < 1e-12*v: continue
            x = (u+v)/2
            if any(s.r(e, x) > mu*x for e in (1, -1)) or any(k < x <= m for k, m in bad): continue
            e = 1 if s.r(1, x)+0 < s.r(-1, x) else -1
            C = s.r(-e, x); t = 2*C+x
            i = bisect.bisect_right(s.t, t); Y = max([e*q for q in s.x[:i]]+[x])
            out.append((u, v, e, Y, C))
        return out
def groups(iv):
    g = []
    for u, v, e, Y, C in iv:
        if g and g[-1]['key'] == (e, Y): g[-1]['x'] = v; g[-1]['Cs'].append((v, C))
        else: g.append(dict(key=(e, Y), xm=u, x=v, C=C, Cs=[(v, C)]))
    return g
def check(s, mu, top, st):
    a = 1/mu; g = groups(s.N(mu, top)); st['groups'] += len(g)
    for h in g:
        e, Y = h['key']; h['rho'] = s.r(e, Y); C, x = h['C'], h['x']; tol = E*(1+C)
        assert C >= h['rho']+Y-tol and x <= Y+tol and x <= mu*Y-C+tol and C <= mu*h['xm']+tol, 'eq2'
    for h, k in zip(g, g[1:]):
        e, Y = h['key']; e2, Y2 = k['key']; C, x, rho = h['C'], h['x'], k['rho']; tol = E*(1+k['C']); X = mu*Y-C
        assert rho >= max(c for _, c in h['Cs'])-tol, 'Lemma 4'
        rp = s.rp(e, Y)
        if (mu*mu-mu-1)*Y < mu*C-tol: assert 2*mu*x <= max(C, (mu-1)*Y)+mu*X+tol, 'inequality (4)'; st['(4)'] += 1
        if rp <= mu*Y-tol and (mu*mu-mu-1)*Y < mu*C-tol: assert 2*mu*x <= C+mu*X+tol, 'Lemma 5 ii'; st['5ii'] += 1
        if rp > mu*Y+tol:
            P = s.last(e, mu*Y)-mu*Y
            assert P >= 2*mu*x-(mu-1)*Y-tol and 2*mu*x <= max(C, (mu-1)*Y)+mu*X+tol, 'Lemma 5'
        if e2 == e:
            a0 = mu > 2 and rho >= C*(mu-1)/(mu-2)-tol
            a1 = rho >= (1-a)*C+2*x-tol
            assert a0 or a1, 'case a'; st['a0' if not a1 else 'a1'] += 1; h['ty'] = 'a'
        else:
            A = Y < Y2 <= mu*Y-rho+tol and k['xm'] >= Y-tol
            b1 = rho >= C+2*x-tol; b2 = rp > mu*Y-tol and rho >= 2*mu*x-(mu-1)*Y-tol
            assert A or b1 or b2, 'case b'; h['ty'] = 'b' if b1 or b2 else 'A'; st['b1' if b1 else 'b2' if b2 else 'A'] += 1
        h['G'] = mu*x/C
    for h, k in zip(g, g[1:]):
        if h.get('ty') == 'A':
            assert mu >= 1+2**.5-1e-6 and not (mu <= 2.71 and k.get('ty') == 'A'), 'Lemma 7'
    return g
def rnd(rng):
    s, big, L, z = rng.choice((1, -1)), [1.0, 1.0], [], rng.uniform(.8, 2.5)
    gr = rng.uniform(.15, 1.3); wig = rng.random()*.7; p = 0.0; ext = {1: .3, -1: .3}
    while max(ext.values()) < 3e3:
        if rng.random() < wig: q = p+rng.choice((1, -1))*rng.random()**2*ext[1]*rng.choice((.1, 1, 1))
        else: s = -s; q = s*max(ext.values())*math.exp(rng.uniform(-.3, 1)*gr*1.6)
        L.append(q); p = q
        for e in (1, -1): ext[e] = max(ext[e], e*q)
    return L+[-s*1e6, s*1e9]
def pos(s, t):
    i = bisect.bisect_right(s.t, t)-1
    if i == len(s.t)-1: return s.x[-1]
    return s.x[i]+(1 if s.x[i+1] > s.x[i] else -1)*(t-s.t[i])
def lemma1(rs, f, mu, rng, st):              # a level x in too few sets N_A must have a bad target y among the levels of the proof
    n = len(rs); Ns = [r.N(mu, 2e3) for r in rs]
    for _ in range(12):
        x = math.exp(rng.uniform(0.01, 7)); cnt = sum(any(u < x < v for u, v, *_ in L) for L in Ns)
        if cnt >= 2*f+2-n: st["L1 ok"] += 1; continue
        ys = {x*(1+1e-9)} | {q[0]*(1+1e-9) for r in rs for e in (1, -1) for q in r.rec[e] if q[0] >= x}
        bad = False
        for y in ys:
            for e in (1, -1):
                T = sorted(2*r.r(e, y)+y for r in rs)[f]
                w = max([T]+[T+y-e*pos(r, T) for r in rs if 2*r.r(e, y)+y > T])
                bad |= w > (1+2*mu)*y*(1-1e-7)
        assert bad, "Lemma 1"; st["L1 bad target"] += 1
if __name__ == "__main__":
    seed, sec = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(seed); t0 = time.time()
    from collections import Counter
    st = Counter(); viol = 0
    while time.time()-t0 < sec:
        L = rnd(rng); s = Robot(L)
        n, f = rng.choice(((3, 1), (4, 2), (5, 2), (6, 3)))
        try: lemma1([Robot(rnd(rng)) for _ in range(n)], f, rng.choice((rng.uniform(1.7, 3), rng.uniform(3, 6))), rng, st)
        except AssertionError as ex: viol += 1; print("VIOLATION", ex)
        for mu in (rng.uniform(1.62, 2.0), rng.uniform(2.0, 2.42), rng.uniform(2.4, 2.7), rng.uniform(2.6, 2.95)):
            st['paths'] += 1
            try: check(s, mu, 2e3, st)
            except AssertionError as ex:
                viol += 1; print('VIOLATION', ex, mu, L[:40])
                if viol > 5: sys.exit(1)
    print('seed', seed, 'violations', viol, dict(st))
    sys.exit(viol > 0)
