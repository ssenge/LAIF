"""check_pl.py pl6_N.json [d ...] : exact check (rational arithmetic, standard library and check_cert.py).
(1) the continuous inequalities for the piecewise linear potential, and the constants C[inc] of the passage to integer d;
(2) for each given d, the discrete pair inequality (*) of PAIRS_TO_LISTS.md with ratio R + (C[0]+C[1])/(4d) (R if N divides d),
    built by check_cert.py's own transition and work function code, and its 4-item run of the algorithm."""
import sys, json, itertools
from fractions import Fraction as F
if not __debug__:
    sys.exit("run without -O: the checks are assert statements")
from check_cert import move, norm, ahead, build, key, check_rule, test_list

def set_rates(c):
    "json: M, rates = [[mark, src, new mark, rate]]; src = (place of new token 0, place of new token 1), -1 = front"
    RATES[:] = [[] for _ in range(c["M"])]
    for m, src, m2, l in c["rates"]:
        assert F(l) > 0 and 0 <= m2 < c["M"]
        RATES[m].append((tuple(src), m2, F(l)))

RATES = []

def states():
    "all pair states (token order, marks); tr[k][z] = (other item ahead of z, [(next state, swap, rate)])"
    st = [(tuple((i, t) for i in (0, 1) for t in (0, 1)), (0, 0))]; ix = {st[0]: 0}; tr = []
    for T, ms in st:
        out = []
        for z in (0, 1):
            L = []
            for src, m2, l in RATES[ms[z]]:
                nt = norm(move(T, z, src)); new = (nt, tuple(m2 if i == z else x for i, x in enumerate(ms)))
                if new not in ix: ix[new] = len(st); st.append(new)
                L.append((ix[new], int(ahead(T, z, 1-z) != ahead(nt, z, 1-z)), l))
            out.append((int(not ahead(T, z, 1-z)), L))
        tr.append(out)
    return st, tr

def check(path):
    c = json.load(open(path)); N, R = c["N"], F(c["R"]); set_rates(c)
    st, tr = states()
    P = [[F(v) for v in row] for row in c["phi"]]
    assert len(P) == len(st) and all(len(r) == 2*N+1 for r in P)
    worst, C, count = F(-10**9), [F(0), F(0)], 0
    for k in range(len(st)):
        for z in (0, 1):
            behind, T = tr[k][z]
            J = [sum(l*(sw + P[t][j] - P[k][j]) for t, sw, l in T) for j in range(2*N+1)]
            sg = 1 if z == 0 else -1
            for i in range(2*N):                               # cell [i/N - 1, (i+1)/N - 1]
                inc = int(i < N) if z == 0 else int(i >= N)    # other item preferred on this cell
                slope = sg*N*(P[k][i+1] - P[k][i])
                for j in (i, i+1):
                    worst = max(worst, slope + J[j] + behind - R*inc); count += 1
                C[inc] = max(C[inc], sg*N*(J[i+1] - J[i]))
            worst = max(worst, J[2*N if z == 0 else 0] + behind); count += 1     # clipped end
    assert worst <= 0, "violated by %s" % float(worst)
    assert R >= F(5, 2) and (2*R - 5)**2 < 17
    return N, R, C, P, st, count

def check_discrete(N, R, C, P, st, d):
    lam = max(sum(l for _, _, l in row) for row in RATES)
    assert d >= N and d >= lam
    extra = [F(0), F(0)] if d % N == 0 else [C[0]/(4*d), C[1]/(4*d)]
    ratio = R + extra[0] + extra[1]
    rule = []
    for m, row in enumerate(RATES):
        probs = [(src, m2, l/d) for src, m2, l in row]
        probs.append(((0, 1), m, 1 - sum(p for _, _, p in probs)))
        rule.append(probs)
    check_rule(rule, 1)
    ix = {s: k for k, s in enumerate(st)}
    states_d, rows = build(rule, d, 1)
    def value(s):
        T, e, ms = s
        x = F((e + d)*N, d); i = min(int(x), 2*N - 1); row = P[ix[T, ms]]
        return d*(row[i] + (x - i)*(row[i+1] - row[i])) - extra[0]*abs(e)
    V = [value(s) for s in states_d]
    worst = max(sum(p*(cost + V[t] - V[k]) for p, cost, t in L) - ratio*inc for k, inc, L in rows)
    assert worst <= 0, "d=%d violated by %s" % (d, float(worst))
    test_list(d, 1, rule, ratio, {key(s): v for s, v in zip(states_d, V)}, n=4, steps=300)
    print("d=%d ok: ratio %.5f, %d inequalities, 4-item run ok" % (d, ratio, len(rows)), flush=True)

if __name__ == "__main__":
    N, R, C, P, st, count = check(sys.argv[1])
    top = F(4561552812, 10**9)                                  # below (5+sqrt 17)/2
    assert (2*top - 5)**2 < 17
    print("%s OK: N=%d states=%d inequalities=%d R=%s=%.5f C0=%.4f C1=%.4f; R+(C0+C1)/(4d) < 4.561552 for d > %.1f"
          % (sys.argv[1], N, len(st), count, R, R, C[0], C[1], (C[0]+C[1])/4/(top - R)))
    for d in map(int, sys.argv[2:]):
        check_discrete(N, R, C, P, st, d)
