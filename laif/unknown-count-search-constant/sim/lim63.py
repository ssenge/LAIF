"""N -> infinity limit of the dual program of unif63/cert63 for a general count set S (numerical estimate only).
At s = 1/sqrt N = 0 the scaled dual conditions have constant coefficients:
  nul_l:  Dh_l + F_l' >= 0
  G_l':   sum_{l in {l', l'+1}} c c [(Dh + F')_l [e = 0] - 2 F_l [e = 1, b != b']] >= 0
  H_l':   -F_{l'+1} >= 0 on the labels with b = 1
with Dh_l = diag(lam_a sqrt(a)). F is discretized on a tau grid (forward differences, constant after the last point).
Value = sum of the entries of F_0(0), an estimate of lim_N max_{k in S} sqrt(k/N) E_k.
usage: lim63.py k1 k2 ... [--n NGRID] [--tmax TMAX]"""
import os, sys
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np

def structure(S):
    S = sorted(S); L = max(S)
    CL = [[a for a in S if l <= a] for l in range(L + 1)]
    GL = [[(b, a) for a in S for b in (0, 1) if lp <= a - b] for lp in range(L + 1)]
    HL = [[u for u in g if u[0] == 1] for g in GL]
    return S, L, CL, GL, HL

def cfac(l, lp, a, b):
    """limit of c_{l,l'}(a,b) / s^e: (sign * sqrt factor, e)"""
    if lp == l: return (1.0, 0) if b == 0 else (np.sqrt(a - l), 1)
    if lp == l - 1: return (-np.sqrt(a - l + 1), 1) if b == 0 else (1.0, 0)
    raise ValueError

def lin_conds(S):
    """each condition as a matrix of dicts {('F'|'dF'|'lam', l, i, j or index): coeff} (constant term key 'one')"""
    S, L, CL, GL, HL = structure(S)
    def E(l, i, j):       # Dh + dF entry
        d = {("dF", l, min(i, j), max(i, j)): 1.0}
        if i == j: d[("lam", S.index(CL[l][i]))] = np.sqrt(CL[l][i])
        return d
    def add(acc, d, c):
        for k, v in d.items(): acc[k] = acc.get(k, 0.0) + c * v
    out = []
    for l in range(L + 1):
        n = len(CL[l]); out.append(("nul", l, [[E(l, i, j) for j in range(n)] for i in range(n)]))
    for lp in range(L + 1):
        g = GL[lp]; G = [[{} for _ in g] for _ in g]
        for p, (b, a) in enumerate(g):
            for q, (b2, a2) in enumerate(g):
                for l in (lp, lp + 1):
                    if l > L or a not in CL[l] or a2 not in CL[l]: continue
                    (h1, e1), (h2, e2) = cfac(l, lp, a, b), cfac(l, lp, a2, b2)
                    i, j = CL[l].index(a), CL[l].index(a2)
                    if e1 + e2 == 0: add(G[p][q], E(l, i, j), h1 * h2)
                    if b != b2 and e1 + e2 == 1: add(G[p][q], {("F", l, min(i, j), max(i, j)): 1.0}, -2 * h1 * h2)
        out.append(("G", lp, G))
    for lp in range(L):
        hl = HL[lp]; H = [[{} for _ in hl] for _ in hl]
        for p, (b, a) in enumerate(hl):
            for q, (b2, a2) in enumerate(hl):
                l = lp + 1
                if a in CL[l] and a2 in CL[l]:
                    H[p][q] = {("F", l, min(CL[l].index(a), CL[l].index(a2)), max(CL[l].index(a), CL[l].index(a2))): -1.0}
        if hl: out.append(("H", lp, H))
    return S, L, CL, out

def solve(S, n=240, tmax=None, tmin=1e-4, verbose=False, fb=None, solver="CLARABEL"):
    import cvxpy as cp
    S, L, CL, conds = lin_conds(S)
    tmax = tmax or 12.0 / np.sqrt(min(S))
    t1 = 0.25 / np.sqrt(max(S))
    tau = np.unique(np.concatenate([[0.0], np.geomspace(tmin, t1, n // 4), np.geomspace(t1, tmax, n - n // 4)]))
    n = len(tau)
    h = np.diff(tau)
    ents = [(l, i, j) for l in range(L + 1) for i in range(len(CL[l])) for j in range(i, len(CL[l]))]
    Fv = {e: cp.Variable(n) for e in ents}
    # midpoint rule: conditions on each interval at its midpoint, plus the last point (F constant after tau_max)
    dF = {e: cp.hstack([(Fv[e][1:] - Fv[e][:-1]) / h, np.zeros(1)]) for e in ents}
    Fm = {e: cp.hstack([(Fv[e][1:] + Fv[e][:-1]) / 2, Fv[e][-1:]]) for e in ents}
    lam = cp.Variable(len(S), nonneg=True)
    def expr(d):
        acc = 0
        for k, c in d.items():
            if k[0] == "F": acc = acc + c * Fm[k[1:]]
            elif k[0] == "dF": acc = acc + c * dF[k[1:]]
            else: acc = acc + c * lam[k[1]]
        return acc
    cons = [cp.sum(lam) == 1]
    if fb is not None: cons += [cp.abs(Fv[e]) <= fb for e in ents]
    for kind, l, Mx in conds:
        m = len(Mx)
        if m == 0: continue
        if m == 1: cons.append(expr(Mx[0][0]) >= 0); continue
        X = [[expr(Mx[i][j]) if Mx[i][j] else np.zeros(n) for j in range(m)] for i in range(m)]
        if m == 2:   # [[x, y], [y, z]] >= 0  <=>  x, z >= 0, ||(2y, x - z)|| <= x + z
            x, y, z = X[0][0], (X[0][1] + X[1][0]) / 2, X[1][1]
            cons += [x >= 0, z >= 0, cp.SOC(x + z, cp.vstack([2 * y, x - z]), axis=0)]
            continue
        for t in range(n):
            Mt = cp.bmat([[X[i][j][t] if not isinstance(X[i][j], np.ndarray) else 0 for j in range(m)] for i in range(m)])
            cons.append((Mt + Mt.T) / 2 >> 0)
    obj = sum(Fv[(0, i, j)][0] * (1 if i == j else 2) for (l, i, j) in ents if l == 0)
    prob = cp.Problem(cp.Maximize(obj), cons)
    if solver == "SCS": prob.solve(solver="SCS", verbose=verbose, eps_abs=1e-7, eps_rel=1e-7, max_iters=200000)
    else: prob.solve(solver="CLARABEL", verbose=verbose, max_iter=500)
    return prob.status, prob.value, lam.value

if __name__ == "__main__":
    args = sys.argv[1:]; kw = {}
    for key, ty in (("--n", int), ("--tmax", float), ("--fb", float), ("--solver", str)):
        if key in args:
            i = args.index(key); kw[key[2:]] = ty(args[i + 1]); del args[i:i + 2]
    S = [int(x) for x in args]
    st, v, lam = solve(S, **kw)
    print("S=%s n=%s: %s value %.6f lam %s" % (S, kw.get("n", 240), st, v, np.round(lam, 4)), flush=True)
