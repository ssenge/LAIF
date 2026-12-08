"""N-uniform dual certificate for zero-error search with k in S unknown (reduced program of multiw.py); setS(S) picks S
(perfect squares, default {1, 4}). The text below describes S = {1, 4}; for general S the blocks are F_l on {a in S: a >= l}.
Potential Y_t = Yt_t = F(t s), s = 1/sqrt N, F(tau) = blocks F_l (l = 0, 1: 2x2 on counts (1, 4); l = 2, 3, 4: 1x1 on 4).
Each of the 9 entries is a combination of 1 and T_k(2 rho_a - 1) (rho_a = a/(tau + a), k = 1..M, for each scale a in A).
With D_l = s Dh_l, Dh = diag(lam_1, 2 lam_4), dF = (F(tau+s) - F(tau))/s, the dual conditions of cert63.py divided by s are
  nul_l:  Dh_l + dF_l >= 0
  G_l':   sum_{l in {l', l'+1}} c_l(u) c_l(v) [(Dh_l + dF_l)(a_u, a_v) - (2/s)[b_u != b_v] F_l(tau+s)(a_u, a_v)] >= 0
  H_l':   -sum_l c_l(u) c_l(v) F_l(tau+s)(a_u, a_v) >= 0          (u, v labels with b = 1)
where c_l(u) = c_{l,l'}(a, b) = s^e h(s^2) are the Clebsch-Gordan coefficients (e = 1 on the small ones), so (2/s) c c is
regular at s = 0. If they hold for every tau >= 0 and s in [0, s0], then for every N >= 1/s0^2 every algorithm has
max_k sqrt(k/N) E_k >= lam_1 E_1/sqrt N + 2 lam_4 E_4/sqrt N >= sum of the entries of F_0(0) (F bounded, infinite horizon).
Fit: unif63.py fit out.json s0 [A1 A2 M margin]   (SDP on a (tau, s) grid)
     unif63.py fititer cert.json [S A M fb margin]   (cutting planes and rounding, as for the stored certificates)
     unif63.py selftest"""
import os, sys, json
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np

def setS(S):
    """configure the count set (default {1, 4}); counts must be perfect squares, so that w_a = sqrt(a) s is exact"""
    global SS, CL, GL, HL, ENT, NB
    SS = sorted(S); assert all(int(round(np.sqrt(a))) ** 2 == a for a in SS)
    NB = max(SS) + 1
    CL = [[a for a in SS if l <= a] for l in range(NB)]
    GL = [[(b, a) for a in SS for b in (0, 1) if lp <= a - b] for lp in range(NB)]
    HL = [[u for u in g if u[0] == 1] for g in GL]
    ENT = [(l, i, j) for l in range(NB) for i in range(len(CL[l])) for j in range(i, len(CL[l]))]

def dh_of(lam):
    """Dh_l = diag(lam_a sqrt(a)), a in CL[l]; lam: list over SS (any numeric type)"""
    return [[[lam[SS.index(a)] * int(round(np.sqrt(a))) if i == j else 0.0 for j, _ in enumerate(CL[l])] for i, a in enumerate(CL[l])] for l in range(NB)]

def lam_of(cert):
    return cert["lam"] if "lam" in cert else [cert["lam1"], 1 - cert["lam1"]]

setS([1, 4])

def cfac(l, lp, a, b):
    """c_{l,l'}(a,b) = sign * s^e * sqrt(num(s^2)/den(s^2)), num/den affine in s^2: returns (sign, e, (n0, n1), (d0, d1))"""
    if lp == l:
        return (1, 0, (1, -(l + a)), (1, -2 * l)) if b == 0 else (1, 1, (a - l, 0), (1, -2 * l))
    if lp == l - 1:
        return (-1, 1, (a - l + 1, 0), (1, -2 * (l - 1))) if b == 0 else (1, 0, (1, -(l - 1 + a)), (1, -2 * (l - 1)))
    raise ValueError

def cval(l, lp, a, b, s):
    sg, e, n, d = cfac(l, lp, a, b); s2 = s * s
    return sg * s ** e * np.sqrt((n[0] + n[1] * s2) / (d[0] + d[1] * s2))

def conds(F, Fp, dF, Dh, s, ops):
    """list of condition matrices (lists of lists). F, Fp, dF: blocks (lists of lists, symmetric) of the backend type;
    Dh: blocks of constants; ops: dict with 'h'(n, d, s) -> sqrt(n/d) factor, 'spow'(x, e, s) -> x s^e, 'zero'"""
    out = []
    E = [[[Dh[l][i][j] + dF[l][i][j] for j in range(len(CL[l]))] for i in range(len(CL[l]))] for l in range(NB)]
    for l in range(NB): out.append(("nul", l, E[l]))
    for lp in range(NB):
        G = [[ops["zero"] for _ in GL[lp]] for _ in GL[lp]]
        for p, (b, a) in enumerate(GL[lp]):
            for q, (b2, a2) in enumerate(GL[lp]):
                if q < p: G[p][q] = G[q][p]; continue
                acc = ops["zero"]
                for l in (lp, lp + 1):
                    if l >= NB or a not in CL[l] or a2 not in CL[l]: continue
                    s1, e1, n1, d1 = cfac(l, lp, a, b); s2_, e2, n2, d2 = cfac(l, lp, a2, b2)
                    hh = ops["h"](n1, d1, s) * ops["h"](n2, d2, s) * (s1 * s2_)
                    i, j = CL[l].index(a), CL[l].index(a2)
                    acc = acc + ops["spow"](hh, e1 + e2, s) * E[l][i][j]
                    if b != b2:                       # e1 + e2 >= 1 here
                        acc = acc - 2 * ops["spow"](hh, e1 + e2 - 1, s) * Fp[l][i][j]
                G[p][q] = acc
        out.append(("G", lp, G))
    for lp in range(NB - 1):
        H = [[ops["zero"] for _ in HL[lp]] for _ in HL[lp]]
        for p, (b, a) in enumerate(HL[lp]):
            for q, (b2, a2) in enumerate(HL[lp]):
                if q < p: H[p][q] = H[q][p]; continue
                acc = ops["zero"]
                for l in (lp, lp + 1):
                    if l >= NB or a not in CL[l] or a2 not in CL[l]: continue
                    s1, e1, n1, d1 = cfac(l, lp, a, b); s2_, e2, n2, d2 = cfac(l, lp, a2, b2)
                    hh = ops["h"](n1, d1, s) * ops["h"](n2, d2, s) * (s1 * s2_)
                    acc = acc - ops["spow"](hh, e1 + e2, s) * Fp[l][CL[l].index(a)][CL[l].index(a2)]
                H[p][q] = acc
        out.append(("H", lp, H))
    return out

# ---------------- basis (floats) ----------------
def basis_float(tau, s, A, M):
    """values phi(tau), phi(tau+s), divided differences dphi (derivative at s = 0); tau may be inf.
    Basis: 1, and T_k(2 rho_a - 1), k = 1..M, for each scale a (Chebyshev polynomials, rho_a = a/(tau + a))."""
    ph, php, dph = [1.0], [1.0], [0.0]
    for a in A:
        r = 0.0 if np.isinf(tau) else a / (tau + a); rp = 0.0 if np.isinf(tau) else a / (tau + s + a)
        u, up = 2 * r - 1, 2 * rp - 1
        T, Tp, TD = [1.0, u], [1.0, up], [0.0, 1.0]          # TD_k = (T_k(up) - T_k(u))/(up - u)
        for k in range(1, M):
            T.append(2 * u * T[k] - T[k - 1]); Tp.append(2 * up * Tp[k] - Tp[k - 1])
            TD.append(2 * Tp[k] + 2 * u * TD[k] - TD[k - 1])
        fac = -2 * r * rp / a                                   # (up - u)/s
        for k in range(1, M + 1):
            ph.append(T[k]); php.append(Tp[k]); dph.append(fac * TD[k])
    return np.array(ph), np.array(php), np.array(dph)

def blocks_from(xrows):
    """xrows: list of len(ENT) entries (any type) in ENT order -> symmetric blocks"""
    B = [[[None] * len(CL[l]) for _ in CL[l]] for l in range(NB)]
    for k, (l, i, j) in enumerate(ENT): B[l][i][j] = B[l][j][i] = xrows[k]
    return B

FOPS = {"h": lambda n, d, s: np.sqrt((n[0] + n[1] * s * s) / (d[0] + d[1] * s * s)), "spow": lambda x, e, s: x * s ** e, "zero": 0.0}

def lin_lmis(pts, A, M):
    """each condition at each (tau, s) as an affine map of z = (vec X (NE x K, row-major), lam_1 .. lam_{m-1}):
    list of (n, C) with C of shape (n*n, nz + 1), last column the constant; lam_m = 1 - sum of the others"""
    K = 1 + len(A) * M; NE = len(ENT); m = len(SS); nz = NE * K + m - 1
    e = lambda i: np.eye(nz + 1)[i]
    one = e(nz)
    lamv = [e(NE * K + i) for i in range(m - 1)]; lamv.append(one - sum(lamv, np.zeros(nz + 1)))
    Dh = dh_of(lamv)
    out = []
    for tau, s in pts:
        ph, php, dph = basis_float(tau, s, A, M)
        def ent(k, v):
            z = np.zeros(nz + 1); z[k * K:(k + 1) * K] = v; return z
        F = blocks_from([ent(k, ph) for k in range(NE)]); Fp = blocks_from([ent(k, php) for k in range(NE)])
        dF = blocks_from([ent(k, dph) for k in range(NE)])
        for kind, l, Mx in conds(F, Fp, dF, Dh, s, FOPS):
            n = len(Mx)
            if n == 0: continue
            C = np.array([[np.broadcast_to(Mx[i][j], (nz + 1,)) for j in range(n)] for i in range(n)], float)
            C = (C + C.transpose(1, 0, 2)) / 2
            from scipy import sparse
            out.append((n, sparse.csr_matrix(C.reshape(n * n, nz + 1))))   # few entries per condition: keep sparse
    return out

def l0_weights():
    """objective: sum of all entries of F_0(0) = sum over ENT with l = 0 of (1 or 2) * entry"""
    return [(k, 1 if i == j else 2) for k, (l, i, j) in enumerate(ENT) if l == 0]

def fit(s0, A=(0.02, 0.5), M=8, margin=1e-4, taus=None, svals=None, lam=None, verbose=False, xb=50.0, tol=1e-6, solver="CLARABEL", points=None, fb=None):
    import cvxpy as cp
    K = 1 + len(A) * M; NE = len(ENT); m = len(SS); nz = NE * K + m - 1
    z = cp.Variable(nz); z1 = cp.hstack([z, 1.0])
    taus = taus if taus is not None else np.unique(np.concatenate([[0.0], np.geomspace(1e-4, 0.05, 60), np.linspace(0.05, 4, 160), np.geomspace(4, 1e4, 40), [np.inf]]))
    svals = svals if svals is not None else [0.0, s0 / 2, s0]
    pts = [(tau, s) for s in svals for tau in taus] if points is None else points
    lz = z[NE * K:]
    cons = ([lz >= 0, cp.sum(lz) <= 1] if lam is None else [lz == np.array(lam[:m - 1], float)]) + [cp.abs(z[:NE * K]) <= xb]
    if fb is not None:                                    # entry bound |F(tau)| <= fb on the tau grid (bounded potential)
        P = np.array([basis_float(t, 0.0, A, M)[0] for t in sorted({p[0] for p in pts})])
        Xz = cp.reshape(z[:NE * K], (NE, K), order="C")
        cons.append(cp.abs(Xz @ P.T) <= fb)
    from scipy import sparse
    one_, two_ = [], []
    for n, C in lin_lmis(pts, A, M):
        if n == 1: one_.append(C)
        elif n == 2: two_.append(C)
        else: cons.append(cp.reshape(C @ z1, (n, n), order="C") >> margin * np.eye(n))
    if one_: cons.append(sparse.vstack(one_).tocsr() @ z1 >= margin)          # 1x1 conditions, stacked
    if two_:                                                                   # 2x2: [[x, y], [y, w]] - margin I >= 0, one stacked SOC
        x = sparse.vstack([C[0] for C in two_]).tocsr() @ z1 - margin
        y = sparse.vstack([C[1] for C in two_]).tocsr() @ z1
        w = sparse.vstack([C[3] for C in two_]).tocsr() @ z1 - margin
        cons.append(cp.SOC(x + w, cp.vstack([2 * y, x - w]), axis=0))
    ph0, _, _ = basis_float(0.0, 0.0, A, M)
    obj = sum(w * (z[k * K:(k + 1) * K] @ ph0) for k, w in l0_weights())
    prob = cp.Problem(cp.Maximize(obj - 1e-6 * cp.sum(cp.abs(z[:NE * K]))), cons)
    if solver == "SCS": prob.solve(solver="SCS", eps_abs=tol, eps_rel=tol, max_iters=200000, verbose=verbose)
    else:
        for tl in (tol, 10 * tol, 100 * tol):              # Clarabel stalls near the optimum here; loosen and retry
            try:
                prob.solve(solver="CLARABEL", tol_gap_abs=tl, tol_gap_rel=tl, tol_feas=tl, tol_ktratio=1e-5, max_iter=2000, verbose=verbose); break
            except Exception as e:
                if tl == 100 * tol: raise
    zv = z.value; lv = list(zv[NE * K:]); lv.append(1 - sum(lv))
    return prob.status, float(obj.value), lv, zv[:NE * K].reshape(NE, K)

def selftest():
    """CG factors against multiw.cg, and the conditions against the finite dual conditions of cert63 at one N"""
    import multiw as MW
    for N in (64, 1024):
        if N < 2 * max(SS) + 8: continue
        s = N ** -0.5
        for l in range(NB):
            for lp in (l, l - 1):
                if lp < 0: continue
                for a in SS:
                    for b in (0, 1):
                        if a not in CL[l] or (b, a) not in GL[lp]: continue
                        assert abs(cval(l, lp, a, b, s) - MW.cg(N, l, lp, a, b)) < 1e-12, (N, l, lp, a, b)
    # random F, Fp: compare the G and H matrices (times s) with A*(D - F) + AZ*(Fp) and -AH*(Fp) of multiw maps
    rng = np.random.default_rng(3); N = max(400, 4 * max(SS) + 16); s = N ** -0.5
    M, MZ = MW.maps(N, SS); S_, L, Cl, Gl, Hl = MW.structure(N, SS)
    assert Cl == CL and Gl == GL and Hl == HL
    rnd = lambda: blocks_from(list(rng.standard_normal(len(ENT))))
    F, Fp = rnd(), rnd(); lam = list(rng.dirichlet(np.ones(len(SS))))
    Dh = dh_of(lam)
    dF = [[[(Fp[l][i][j] - F[l][i][j]) / s for j in range(len(CL[l]))] for i in range(len(CL[l]))] for l in range(NB)]
    got = {(k, l): np.array(Mx, float) for k, l, Mx in conds(F, Fp, dF, Dh, s, FOPS) if len(Mx)}
    hidx = [[Gl[lp].index(u) for u in Hl[lp]] for lp in range(NB)]
    for lp in range(NB):
        g = 0; h = 0
        for l in (lp, lp + 1):
            if (l, lp) not in M: continue
            Dl = s * np.array(Dh[l]); g = g + np.einsum("ijpq,ij->pq", M[l, lp], Dl - np.array(F[l])) + np.einsum("ijpq,ij->pq", MZ[l, lp], np.array(Fp[l]))
            if hidx[lp]: h = h - np.einsum("ijpq,ij->pq", M[l, lp][:, :, hidx[lp]][:, :, :, hidx[lp]], np.array(Fp[l]))
        assert np.abs(g / s - got["G", lp]).max() < 1e-9 * max(1, np.abs(g / s).max()), lp
        if hidx[lp]: assert np.abs(h - got["H", lp]).max() < 1e-9, lp
    print("unif63 selftest ok, S =", SS)

if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        for S in ([1, 4], [1, 4, 16], [1, 16]): setS(S); selftest()
        setS([1, 4]); sys.exit()
    if sys.argv[1] == "fititer":
        # fititer out.json: the stored S = {1, 4} certificate (s0 = 1/32, |F| <= 20, margin 1e-4)
        # fititer out.json S A M fb margin: e.g. 1,4,16 0.025,0.1,1 6 30 1e-3 (the stored S = {1, 4, 16} certificate)
        from fractions import Fraction as Fr
        if len(sys.argv) > 3:
            setS([int(x) for x in sys.argv[3].split(",")]); A = tuple(float(x) for x in sys.argv[4].split(","))
            M, fb, mg = int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
            taus = np.unique(np.concatenate([[0.0], np.geomspace(1e-4, 0.3, 90), np.linspace(0.3, 4, 40), np.geomspace(4, 50, 6), [np.inf]]))
            X, l1, v = fit_iter(1 / 32, A, M, mg, 1e3, rounds=6, fb=fb, taus=taus)
        else:
            A, M = (0.1, 1.0), 6
            X, l1, v = fit_iter(1 / 32, A, M, 1e-4, 1e3, rounds=5, fb=20)
        c = make_cert(X, l1, A, M, 1 / 32, 0.0, 0.0)
        json.dump(c, open(sys.argv[2], "w")); print("wrote", sys.argv[2], float(Fr(c["lb_exact"]))); sys.exit()
    if sys.argv[1] == "fit":
        out, s0 = sys.argv[2], float(sys.argv[3])
        A = (float(sys.argv[4]), float(sys.argv[5])) if len(sys.argv) > 5 else (0.02, 0.5)
        M = int(sys.argv[6]) if len(sys.argv) > 6 else 8
        mg = float(sys.argv[7]) if len(sys.argv) > 7 else 1e-4
        st, v, l1, X = fit(s0, A, M, mg)
        print("fit s0=%g A=%s M=%d margin=%g: %s value %.6f lam %s" % (s0, A, M, mg, st, v, np.round(l1, 4)), flush=True)
        json.dump({"S": SS, "s0": s0, "A": A, "M": M, "lam": l1, "X": X.tolist(), "value": v}, open(out, "w"))

def float_check(X, lam, A, M, s0, taus=None, svals=None, allbad=False):
    """min eigenvalue of every condition over a dense (tau, s) grid (floats; diagnostic only); lam: list over SS"""
    taus = taus if taus is not None else np.unique(np.concatenate([[0.0], np.geomspace(1e-6, 0.05, 400), np.linspace(0.05, 6, 1200), np.geomspace(6, 1e6, 200), [np.inf]]))
    svals = svals if svals is not None else np.linspace(0, s0, 9)
    Dh = dh_of(lam)
    worst = (np.inf, None); bad = []
    for s in svals:
        for tau in taus:
            ph, php, dph = basis_float(tau, s, A, M)
            F = blocks_from(list(X @ ph)); Fp = blocks_from(list(X @ php)); dF = blocks_from(list(X @ dph))
            for kind, l, Mx in conds(F, Fp, dF, Dh, s, FOPS):
                if len(Mx):
                    e = np.linalg.eigvalsh(np.array(Mx, float)).min()
                    if e < worst[0]: worst = (e, (kind, l, tau, s))
                    if allbad and e < 0: bad.append((e, tau, s))
    return (worst, bad) if allbad else worst

def make_cert(X, lam, A, M, s0, mu, eps, out=None):
    """round to dyadics and mix with the strictly feasible constant potential F = -eps I (weight mu)"""
    from fractions import Fraction as Fr
    Xs = np.zeros_like(X)
    for k, (l, i, j) in enumerate(ENT):
        if i == j: Xs[k, 0] = -eps
    Xm = (1 - mu) * np.asarray(X) + mu * Xs
    Xq = np.round(Xm * 2 ** 30) / 2 ** 30
    lq = [round(max(x, 0.0) * 2 ** 20) / 2 ** 20 for x in lam[:-1]]; lq.append(float(1 - sum(Fr(x) for x in lq)))
    assert lq[-1] >= 0 and sum(Fr(x) for x in lq) == 1
    ph0, _, _ = basis_float(0.0, 0.0, A, M)
    val = sum(w * (Xq[k] @ ph0) for k, w in l0_weights())
    cert = {"S": SS, "s0": s0, "A": list(A), "M": M, "lam": lq, "X": Xq.tolist(), "value": float(val), "mu": mu, "eps": eps}
    if len(SS) == 2: cert["lam1"] = lq[0]
    lb = sum(w * sum(Fr(x) for x in cert["X"][k]) for k, w in l0_weights())
    cert["lb_exact"] = str(lb)
    if out: json.dump(cert, open(out, "w"))
    return cert

def fit_iter(s0, A, M, margin, xb, rounds=6, out=None, fb=None, tol=1e-4, lam=None, taus=None):
    """cutting planes: fit on a grid, add the violated points of a dense grid, refit"""
    taus = taus if taus is not None else np.unique(np.concatenate([[0.0], np.geomspace(1e-4, 0.3, 80), np.linspace(0.3, 4, 40), np.geomspace(4, 50, 6), [np.inf]]))
    pts = [(t, s) for s in (0.0, s0 / 4, s0 / 2, s0) for t in taus]
    for r in range(rounds):
        st, v, l1, X = fit(s0, A, M, margin, xb=xb, tol=tol, points=pts, fb=fb, lam=lam)
        worst, bad = float_check(X, l1, A, M, s0, allbad=True)
        print("round %d: %d points, %s value %.6f lam %s, worst %.3g at %s, %d bad" % (r, len(pts), st, v, np.round(l1, 4), worst[0], worst[1], len(bad)), flush=True)
        if out: json.dump({"S": SS, "X": X.tolist(), "lam": list(l1), "A": list(A), "M": M, "s0": s0, "value": v}, open(out, "w"))
        if not bad: break
        bad.sort(); new = {(t, s) for _, t, s in bad[:300]}
        pts = sorted(set(pts) | new, key=lambda p: (p[1], p[0]))
    return X, l1, v
