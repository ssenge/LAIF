"""Exact checks for PROOF.md (Theorem 1, Propositions 7 to 10, Section 1). Rational arithmetic; the dimensions of symmetry spaces are nullities
modulo a large prime (an upper bound for the nullity over Q, compared with elements known to exist).
Run: nice -n 15 python check.py"""
import itertools, json, os, random
from fractions import Fraction as Fr

P = 2**31 - 1
random.seed(1)

def zeros(a, b): return [[Fr(0)] * b for _ in range(a)]
def eye(n, s=1): return [[Fr(s * (i == j)) for j in range(n)] for i in range(n)]
def mul(A, B):
    Bt = list(zip(*B))
    return [[sum((x * y for x, y in zip(r, c) if x and y), Fr(0)) for c in Bt] for r in A]
def tr(A): return [list(r) for r in zip(*A)]
def sc(a, A): return [[a * x for x in r] for r in A]
def add(A, B): return [[x + y for x, y in zip(r, s)] for r, s in zip(A, B)]
def dsum(*Ms):
    n = sum(map(len, Ms)); R = zeros(n, n); o = 0
    for M in Ms:
        for i, r in enumerate(M):
            for j, x in enumerate(r): R[o + i][o + j] = Fr(x)
        o += len(M)
    return R
def kron(A, B): return [[Fr(a) * b for a in ra for b in rb] for ra in A for rb in B]
def inv(A):
    n = len(A); M = [list(map(Fr, r)) + e for r, e in zip(A, eye(n))]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        d = M[c][c]; M[c] = [x / d for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]

def nullspace(rows, nv, field=None):
    """Basis of the null space; field None = rationals, else modulo that prime."""
    if field: rows = [[x.numerator * pow(x.denominator, -1, field) % field if x else 0 for x in map(Fr, r)] for r in rows]
    piv = {}
    for r in rows:
        r = list(r)
        for c, q in piv.items():
            if r[c]:
                f = r[c]; r = [(x - f * y) % field if field else x - f * y for x, y in zip(r, q)]
        c = next((i for i, x in enumerate(r) if x), None)
        if c is None: continue
        d = pow(r[c], -1, field) if field else 1 / Fr(r[c])
        r = [x * d % field if field else x * d for x in r]
        for k, q in piv.items():
            if q[c]:
                f = q[c]; piv[k] = [(x - f * y) % field if field else x - f * y for x, y in zip(q, r)]
        piv[c] = r
    out = []
    for f in (i for i in range(nv) if i not in piv):
        v = [Fr(0)] * nv; v[f] = Fr(1)
        for c, q in piv.items(): v[c] = -q[f] % field if field else -q[f]
        out.append(v)
    return out

def symspace(fam, kind, field=P):
    """X with XA=AX (C), XA=-AX (S), X A^T=A X (+), X A^T=-A X (-), for all A in fam."""
    n = len(fam[0]); rows = []; s = 1 if kind in "C+" else -1
    for A in fam:
        M = A if kind in "CS" else tr(A)
        for i in range(n):
            for j in range(n):
                r = [Fr(0)] * (n * n)
                for k in range(n):
                    r[i * n + k] += M[k][j]
                    r[k * n + j] -= s * A[i][k]
                if any(r): rows.append(r)
    return [[v[i * n:(i + 1) * n] for i in range(n)] for v in nullspace(rows, n * n, field)]

def family(dat, n):
    """All real n x n matrices with the symmetries of the datum."""
    rows = []
    for t, X in dat.items():
        for i in range(n):
            for j in range(n):
                r = [Fr(0)] * (n * n)
                for k in range(n):
                    if t == "S": r[k * n + j] += X[i][k]; r[i * n + k] += X[k][j]
                    else:
                        r[j * n + k] += X[i][k]              # (X A^T)_ij = sum X_ik A_jk
                        r[i * n + k] -= (1 if t == "+" else -1) * X[k][j]
                rows.append(r)
    return [[v[i * n:(i + 1) * n] for i in range(n)] for v in nullspace(rows, n * n)]

X2, J2, Z2 = [[0, 1], [1, 0]], [[0, 1], [-1, 0]], [[1, 0], [0, -1]]
D = lambda *d: [[Fr(d[i]) if i == j else Fr(0) for j in range(len(d))] for i in range(len(d))]
def complete(dat):
    if "S" in dat and "+" in dat:                          # R- = +-S^{-1}R+, sign of R- irrelevant
        dat["-"] = mul(inv(dat["S"]), dat["+"])
    return dat
def signs(dat):
    out = {}
    for t, X in dat.items():
        Y = mul(X, X) if t == "S" else mul(X, inv(tr(X)))
        assert Y in (eye(len(X)), eye(len(X), -1)), t
        out[t] = int(Y[0][0])
    return out

I = eye
# class: (signs +,-,S ; bulk datum at the smallest listed m)
BULK = {
 "AI": ({}, 2, {}),
 "AI+": ({"S": 1}, 3, {"S": D(1, 1, -1)}),
 "AI-": ({"S": -1}, 4, {"S": kron(J2, I(2))}),
 "BDI+dagger": ({"+": 1}, 2, {"+": D(1, -1)}),
 "DIII+dagger": ({"+": -1}, 4, {"+": kron(J2, I(2))}),
 "BDI": ({"-": 1}, 3, {"-": D(1, 1, -1)}),
 "CI": ({"-": -1}, 2, {"-": J2}),
 "BDI++": ({"+": 1, "-": 1, "S": 1}, 3, {"S": D(1, 1, -1), "+": I(3)}),
 "CI+-": ({"+": 1, "-": -1, "S": 1}, 2, {"S": Z2, "+": X2}),
 "BDI+-": ({"+": -1, "-": 1, "S": 1}, 6, {"S": kron(Z2, I(3)), "+": kron(J2, I(3))}),
 "CI++": ({"+": -1, "-": -1, "S": 1}, 4, {"S": kron(Z2, I(2)), "+": kron(I(2), J2)}),
 "BDI-+": ({"+": 1, "-": 1, "S": -1}, 4, {"S": kron(J2, I(2)), "+": kron(Z2, I(2))}),
 "CI--": ({"+": 1, "-": -1, "S": -1}, 2, {"S": J2, "+": I(2)}),
 "BDI--": ({"+": -1, "-": 1, "S": -1}, 6, {"S": kron(J2, I(3)), "+": kron(J2, I(3))}),
 "CI-+": ({"+": -1, "-": -1, "S": -1}, 4, {"S": kron(J2, I(2)), "+": kron(Z2, J2)}),
}

def prob_block(sg, eps):
    """Datum on the forced block V0 and the matrix A0 there; copies = 2 for Kramers classes."""
    kram = sg.get("+") == -1; chiral = "S" in sg or "-" in sg
    cop = I(2) if kram else I(1); form = J2 if kram else I(1)
    if not chiral: return ({"+": form} if "+" in sg else {}), I(len(cop))
    A0 = kron(Z2, cop); d = {}
    if "S" in sg: d["S"] = kron(X2 if sg["S"] == 1 else J2, cop)
    if "+" in sg: d["+"] = kron(I(2) if eps == 1 else Z2, form)
    if "-" in sg and "+" not in sg: d["-"] = [list(map(Fr, r)) for r in (X2 if sg["-"] == 1 else J2)]
    return complete(d), A0

def ortho(k, hub):
    """Orthogonal rational basis of R^k: all ones, then Helmert vectors (the first one is the hub vector)."""
    return [[Fr(1)] * k] + [[Fr(0)] * i + [Fr(k - 1 - i)] + [Fr(-1)] * (k - 1 - i) for i in range(k - 1)]

def unit(L):
    """Dimension of the commutant of {L, L^T}. 1 means: only scalar unitaries commute with L."""
    return len(symspace([L, tr(L)], "C"))

def zerosum(k, lo=-3, hi=3):
    while True:
        z = [Fr(random.randint(lo, hi)) for _ in range(k)]; z[-1] -= sum(z)
        if any(z): return z

def basis_ergodic(n):
    """Columns pi, hub vector, rest; pi = (e+z)/n, i.e. the orthogonal basis moved by 1 + z e^T/n."""
    z = [x / (12 * n) for x in zerosum(n)]
    b = ortho(n, 1); b[0] = [(1 + x) / n for x in z]
    return tr(b)

def basis_transient(m):
    """F1 = m+1 states, F2 = one state, two transient states (Theorem 1, chiral classes with antisymmetric R+)."""
    N1, n = m + 1, m + 4
    q = [Fr(random.randint(20, 30)) for _ in range(N1)]
    p1 = [x / sum(q) for x in q] + [Fr(0)] * 3; p2 = [Fr(i == N1) for i in range(n)]
    ws = []
    for k in range(2):
        q = [Fr(random.randint(1, 9)) for _ in range(N1 + 1)]
        ws.append([Fr(i == N1 + 1 + k) - (q[i] / sum(q) if i <= N1 else 0) for i in range(n)])
    return tr([p1, p2] + ws + [v + [Fr(0)] * 3 for v in ortho(N1, 0)[1:]])

def basis_diii(r):
    """F1 = r+1 states, F2 = one state, r transient states; columns pi1, pi2, w_1..w_r, f_1..f_r."""
    N1, n = r + 1, 2 * r + 2
    w = [v + [Fr(0)] * (r + 1) for v in ortho(N1, 0)[1:]]
    p1 = [Fr(1, N1)] * N1 + [Fr(0)] * (r + 1); p2 = [Fr(i == N1) for i in range(n)]
    f = []
    for j in range(r):
        al = Fr(1, j + 2)
        v = [sum(x) for x in zip(*w[1:])] if j == 0 else w[0]
        rho = [(1 - al) * a + al * b + Fr(1, 8 * N1 * r) * c for a, b, c in zip(p1, p2, v)]
        f.append([Fr(i == N1 + 1 + j) - x for i, x in enumerate(rho)])
    return tr([p1, p2] + w + f)

def build(name):
    sg, m, bd = BULK[name]; bd = complete({k: [list(map(Fr, r)) for r in v] for k, v in bd.items()})
    eps = sg["+"] * sg["-"] * sg["S"] if len(sg) == 3 else 1
    d0, A0 = prob_block(sg, eps); n0 = len(A0); n = n0 + m
    kram = sg.get("+") == -1; chiral = "S" in sg or "-" in sg
    T = basis_diii(m // 2) if name == "DIII+dagger" else basis_transient(m) if kram else basis_ergodic(n)
    Ti = inv(T); conj = lambda M: mul(mul(T, M), Ti); dat = {}
    for t in sg:
        X = dsum(d0[t], bd[t])
        dat[t] = conj(X) if t == "S" else mul(mul(T, X), tr(T))
    assert signs(bd) == sg and signs(dat) == sg, (name, signs(bd), signs(dat))
    if len(sg) == 3: assert dat["S"] in [sc(x, mul(dat["+"], inv(tr(dat["-"])))) for x in (1, -1)]
    bulk = family(bd, m)
    if name == "DIII+dagger":                                # members [[a, k], [0, a^T]] only
        bulk = [B for B in span_zero(bulk, [(i, j) for i in range(m // 2, m) for j in range(m // 2)])]
    if chiral: base = conj(dsum(A0, zeros(m, m)))
    else: base = conj(dsum(A0, eye(m, Fr(-n0, m))))
    dirs = []
    for B in bulk:
        t = sum(B[i][i] for i in range(m)) / m
        C = [[B[i][j] - t * (i == j) for j in range(m)] for i in range(m)]
        if any(map(any, C)): dirs.append(conj(dsum(zeros(n0, n0), C)))
    return sg, n, m, dat, bulk, base, dirs

def span_zero(F, places):
    """Subspace of span F with zeros at the given places."""
    out = []
    for v in nullspace([[M[i][j] for M in F] for i, j in places], len(F)):
        S_ = zeros(len(F[0]), len(F[0]))
        for a, M in zip(v, F): S_ = add(S_, sc(a, M))
        out.append(S_)
    return out

def satisfies(A, dat):
    for t, X in dat.items():
        L, R = (mul(X, A), mul(A, X)) if t == "S" else (mul(X, tr(A)), mul(A, X))
        assert L == (R if t == "+" else sc(-1, R)), t

def markov(name, store, tries=5):
    sg, n, m, dat, bulk, base, dirs = build(name)
    off = [(i, j) for i in range(n) for j in range(n) if i != j]
    assert min(base[i][j] for i, j in off) >= 0
    for _ in range(4000):                                    # random small member; signs where the base rate is 0
        g = zeros(n, n)
        for d in dirs: g = add(g, sc(Fr(random.choice([-3, -2, -1, 1, 2, 3])), d))
        if all(g[i][j] >= 0 for i, j in off if base[i][j] == 0): break
    else: raise AssertionError(name)
    r = max([-g[i][j] / base[i][j] for i, j in off if base[i][j]] + [Fr(1)])
    A = add(base, sc(Fr(1, int(2 * r) + 1), g))
    satisfies(A, dat)
    assert all(A[i][j] >= 0 for i, j in off) and sum(A[i][i] for i in range(n)) == 0
    assert all(sum(A[i][j] for i in range(n)) == 1 for j in range(n))
    zero = sum(A[i][j] == 0 for i, j in off)
    assert zero == 0 or sg.get("+") == -1
    L = add(A, eye(n, -1)); u = unit(L)
    if u != 1:                                               # unlucky choice of z: the condition is generic
        assert tries, name
        return markov(name, store, tries - 1)
    dims = {k: len(symspace(bulk, k)) for k in "CS+-"}
    want = {k: int(k == "C" or k in sg) for k in "CS+-"}
    assert dims == want, (name, dims)
    store[name] = {"n": n, "L": [[str(x) for x in r_] for r_ in L],
                   **{"R" + t if t != "S" else "S": [[str(x) for x in r_] for r_ in X] for t, X in dat.items()}}
    pos = min(A[i][j] for i, j in off if A[i][j])
    print(f"{name:12s} n={n:2d} unit(L)={u} bulk m={m} dim(bulk family)={len(bulk):2d} bulk sym dims {dims} zero rates {zero} min positive rate {float(pos):.4f}", flush=True)

def det_nonzero(X):
    try: inv(X); return True
    except StopIteration: return False

def extra(fam, kind, sign, tries=20):
    """Exact search for an invertible X of this type with the given sign of the normalised square (R types only)."""
    B = symspace(fam, kind, None); n = len(fam[0])
    B = [add(M, sc(sign, tr(M))) for M in B]                # the spaces are closed under transposition
    for _ in range(tries):
        X = zeros(n, n)
        for M in B: X = add(X, sc(Fr(random.randint(-3, 3)), M))
        if det_nonzero(X):
            for A in fam: satisfies(A, {kind: X})
            assert tr(X) == sc(sign, X); return True
    return False

if __name__ == "__main__":
    store = {}
    for c in BULK: markov(c, store)
    json.dump(store, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "generators.json"), "w"), indent=0)

    print("DIII+dagger, n = 8 (r = 3): bulk [[a,k],[0,a^T]]")
    F = span_zero(family({"+": kron(J2, I(3))}, 6), [(i, j) for i in range(3, 6) for j in range(3)])
    print("   ", len(F), {k: len(symspace(F, k)) for k in "CS+-"})

    print("Two states, rates 1 and 2: labels carried by this one matrix; unit(L) =", end=" ")
    L2 = [[Fr(-1), Fr(2)], [Fr(1), Fr(-2)]]; A2 = add(L2, eye(2, Fr(3, 2))); print(unit(L2))
    V = [[Fr(2, 3), Fr(1)], [Fr(1, 3), Fr(-1)]]
    for g in (1, -1):
        for s2 in (1, -1):
            d2 = {"+": mul(mul(V, D(1, g)), tr(V)), "-": mul(mul(V, [[Fr(0), Fr(1)], [Fr(s2), Fr(0)]]), tr(V))}
            d2["S"] = mul(d2["+"], inv(tr(d2["-"]))); satisfies(A2, d2); sg2 = signs(d2)
            print("    signs", sg2, "class", [c for c in BULK if BULK[c][0] == sg2])

    print("smaller bulks (lower bounds): an extra sign exists")
    for c, dat, kind, sign in [
        ("BDI+- m=4", {"S": kron(Z2, I(2)), "+": kron(J2, I(2))}, "+", 1),
        ("BDI-- m=4 definite", {"S": kron(J2, I(2)), "+": kron(J2, I(2))}, "+", 1),
        ("BDI-- m=4 indefinite", {"S": kron(J2, I(2)), "+": kron(J2, D(1, -1))}, "+", 1),
        ("BDI-+ m=2", {"S": [list(map(Fr, r)) for r in J2], "+": D(1, -1)}, "-", -1),
        ("DIII+dagger m=2", {"+": [list(map(Fr, r)) for r in J2]}, "+", 1)]:
        dat = complete(dat); fam = family(dat, len(dat["+"]))
        assert extra(fam, kind, sign); print("  ", c, signs(dat), "family dim", len(fam), "-> extra R", kind, "sign", sign)

    print("BDI, whole space, 3 states: L = c(J/3 - vv^T/6 - 1) + t(w1^T - v w^T)")
    one, v, w = [Fr(1)] * 3, [Fr(2), Fr(-1), Fr(-1)], [Fr(0), Fr(1), Fr(-1)]
    out = lambda a, b: [[x * y for y in b] for x in a]
    A0 = add(sc(Fr(1, 3), out(one, one)), sc(Fr(-1, 6), out(v, v))); N = add(out(w, one), sc(-1, out(v, w)))
    R = add(add(out(one, v), out(v, one)), sc(Fr(3, 2), out(w, w)))
    fam = [A0, N]
    for A in fam: satisfies(A, {"-": R})
    print("   dims", {k: len(symspace(fam, k)) for k in "CS+-"}, "unit(L)", unit(add(add(A0, sc(Fr(1, 12), N)), eye(3, -1))), "A at c=1,t=1/12:", [[str(x) for x in r] for r in add(A0, sc(Fr(1, 12), N))])

    print("BDI: two independent two-state units, R- = J x J")
    R = kron(J2, J2); fam4 = family({"-": R}, 4)
    one_body = [kron(M, I(2)) for M in (X2, J2, Z2)] + [kron(I(2), M) for M in (X2, J2, Z2)]
    for A in one_body: satisfies(A, {"-": R})
    assert len(fam4) == 6
    a_, b_ = [[Fr(-1, 2), 0], [1, Fr(1, 2)]], [[Fr(1, 2), 1], [0, Fr(-1, 2)]]  # L' for rate 1->2 and 2->1
    sw = [kron(a_, I(2)), kron(b_, I(2)), kron(I(2), a_), kron(I(2), b_)]
    print("   dims", {k: len(symspace(sw, k)) for k in "CS+-"}, "extra S/R+ are singular:",
          [not det_nonzero(X) for k in "S+" for X in symspace(sw, k, None)])

    one = lambda a, b: [[Fr(-a), Fr(b)], [Fr(a), Fr(-b)]]
    two = lambda p, q: add(kron(p, I(2)), kron(I(2), q))
    print("   unit(L): generic", unit(two(one(1, 2), one(3, 1))), " equal units", unit(two(one(1, 2), one(1, 2))),
          " one symmetric unit", unit(two(one(1, 1), one(3, 1))))
    print("Six-state generator of the two public Lean files: symmetric R+ on the same single matrix")
    L = [[-1, 3, 0, 0, 0, 0], [1, -3, 0, 0, 0, 1], [0, 0, -1, 3, 2, 0], [0, 0, 1, -3, 0, 1], [0, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, -2]]
    A = add(L, eye(6, 2))
    print("   ", {(k, s): extra([A], k, s) for k in "+-" for s in (1, -1)})

    L = [list(map(Fr, r)) for r in L]
    print("    unit(L) =", unit(L), " A^3 = 4A:", mul(mul(A, A), A) == sc(4, A), " commutant dim", len(symspace([A], "C")))

    print("CI-+ as sampled in the paper: R+ = W (+_j s_j Y x 1) W^T, W orthogonal")
    for n in (4, 8):
        for pat in range(1, n):
            for _ in range(5000):
                M = zeros(n, n)
                for i in range(n):
                    for j in range(i): M[i][j] = Fr(random.randint(-5, 5), random.randint(1, 3)); M[j][i] = -M[i][j]
                W = mul(add(eye(n), sc(-1, M)), inv(add(eye(n), M)))
                K = mul(mul(W, dsum(*[sc(Fr(q + 1), kron(J2, I(2))) for q in range(n // 4)])), tr(W))
                p = [sum(r) for r in K]
                h = mul(inv(K), [[x if i < pat else Fr(0)] for i, x in enumerate(p)])
                if 0 not in p and len({x[0] for x in h}) == n: break
            else: raise AssertionError((n, pat))
    print("    witness found for every split pattern, n = 4, 8")

    print("Random antisymmetric R+: h = R^-1 (R1)_+ has distinct entries, R1 has no zero entry")
    for n in (4, 6, 8):
        for pat in range(1, n):
            ok = False
            for _ in range(200):
                K = zeros(n, n)
                for i in range(n):
                    for j in range(i): K[i][j] = Fr(random.randint(-99, 99)); K[j][i] = -K[i][j]
                if not det_nonzero(K): continue
                p = [sum(r) for r in K]
                if 0 in p: continue
                h = mul(inv(K), [[x if i < pat else Fr(0)] for i, x in enumerate(p)])
                if len({x[0] for x in h}) == n: ok = True; break
            assert ok
    print("    witness found for every split pattern, n = 4, 6, 8")

    print("The paper's data in the computational basis (W = 1)")
    def interior(dat, n):
        F = family(dat, n); rows = []           # impose equal column sums
        for j in range(1, n): rows.append([sum(M[i][j] - M[i][0] for i in range(n)) for M in F])
        rows.append([sum(M[i][i] for i in range(n)) for M in F])
        out = []
        for v in nullspace(rows, len(F)):
            S_ = zeros(n, n)
            for a, M in zip(v, F): S_ = add(S_, sc(a, M))
            out.append(S_)
        return out
    for c, dat, n in [("AI+ N=2", {"S": kron(Z2, I(2))}, 4), ("AI+ N=3", {"S": kron(Z2, I(3))}, 6),
                      ("BDI+dagger N=2", {"+": kron(X2, I(2))}, 4), ("CI+- N=2", {"S": kron(Z2, I(2)), "+": kron(X2, I(2))}, 4),
                      ("BDI++ N=1", {"S": kron(Z2, Z2), "+": kron(X2, X2)}, 4),
                      ("BDI++ N=2", {"S": kron(kron(Z2, Z2), I(2)), "+": kron(kron(X2, X2), I(2))}, 8)]:
        dat = complete(dat); F = interior(dat, n)
        print("   ", c, signs(dat), "family dim", len(F), "sym dims", {k: len(symspace(F, k)) for k in "CS+-"},
              "opposite R signs:", {t: extra(F, t, -signs(dat)[t]) for t in dat if t != "S"},
              "extra R types:", {t: [extra(F, t, s) for s in (1, -1)] for t in "+-" if t not in dat})
    a4, b4 = [[Fr(1, 3), Fr(3, 5)], [Fr(2, 3), Fr(2, 5)]], [[Fr(2, 7), Fr(1, 9)], [Fr(5, 7), Fr(8, 9)]]
    A4 = [[Fr(0)] * 2 + r for r in a4] + [r + [Fr(0)] * 2 for r in b4]
    satisfies(A4, {"S": kron(Z2, I(2))}); assert unit(add(A4, eye(4, -1))) == 1
    print("AI+ with four states: unit(L) = 1")
    print("all assertions passed")
