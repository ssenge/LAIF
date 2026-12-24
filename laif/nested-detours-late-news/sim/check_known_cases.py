"""Checks for README.md, Theorem 9: the linear program for closures in round 0, its rule replayed vehicle by vehicle, and the probabilities that prove the lower bound."""
import numpy as np, scipy.sparse as sp
from itertools import combinations
from scipy.optimize import linprog
from check_circles import Net
from check_any_change import build, paths
def program(N, cases, T, mean=None):
    """cases: lists of roads that close in round 0. A vehicle's choice may depend on all news of the nodes it has passed. Returns the least worst loss (or mean loss with weights) and the loss in each case."""
    K = len(N.b); O = [int(np.argmax(b)) for b in N.b]; E = [int(np.argmin(b)) for b in N.b]; caps = []; opt = []
    for s in cases: R = N.C.copy(); R[list(s)] = 0; caps.append(R); old = N.C; N.C, N.memo = R, {}; opt.append(N.val(N.best(list(range(N.m)), N.b, None), list(range(N.m)), R)); N.C = old
    N.memo = {}; seen = lambda v, k, s: frozenset(i for i in s if N.D[v, N.ro[i][0]] <= k)
    ix, rows, cols, vals, rhs, nr = {}, [], [], [], [], 0; load = {}
    def var(key): return ix.setdefault(key, len(ix))
    done = set(); eq = []
    for q in range(K):
        P = list(paths(N, O[q], E[q])); pre = {p[:j] for p in P for j in range(len(p) + 1)}; nxt = {}
        for p in pre:
            if p: nxt.setdefault(p[:-1], []).append(p)
        for k in range(T):
            for c, s in enumerate(cases):
                def note(p):  # news of all nodes passed before the last road of p was chosen
                    v = [O[q]] + [N.ro[i][1] for i in p[:-1]]; return tuple(seen(u, k, s) for u in v)
                for p in pre:
                    if p: load.setdefault((c, k, p[-1]), []).append(var((q, k, p, note(p))))
                    if p in nxt:
                        key = (q, k, p, note(nxt[p][0]))
                        if key not in done: done.add(key); eq.append(([var((q, k, a, note(a))) for a in nxt[p]], var((q, k, p, note(p))) if p else None, N.b[q].max()))
    nf = len(ix); S = len(cases); over = {key: nf + j for j, key in enumerate(load)}; z = nf + len(over); tot = z + 1
    A, b = sp.lil_matrix((len(load) + S, tot)), np.zeros(len(load) + S); L = sp.lil_matrix((S, tot))
    for j, ((c, k, i), V) in enumerate(load.items()):
        for v in V: A[j, v] += 1; L[c, v] += N.c[i]
        A[j, over[c, k, i]] = -1; b[j] = caps[c][i]; L[c, over[c, k, i]] += N.Lam
    B, d = sp.lil_matrix((len(eq), tot)), np.zeros(len(eq))
    for j, (out, into, dem) in enumerate(eq):
        for v in out: B[j, v] += 1
        if into is None: d[j] = dem
        else: B[j, into] -= 1
    base = T * np.array(opt); w = np.zeros(tot); L = L.tocsr()
    if mean is None: A[len(load):] = L; A[len(load):, z] = -1; b[len(load):] = base; w[z] = 1
    else: w = np.asarray(mean @ L).ravel()
    r = linprog(w, A.tocsr(), b, B.tocsr(), d, bounds=[(0, None)] * z + [(None, None)], method="highs"); assert r.status == 0, r.message
    if mean is not None: return r.fun - mean @ base
    each = np.zeros(S)  # replay: the rule is read off as proportions, every case is simulated from the demand on
    for c, s in enumerate(cases):
        for k in range(T):
            F = np.zeros(N.m)
            for q in range(K):
                P = list(paths(N, O[q], E[q]))
                def go(p, v, notes, y):
                    if v == E[q] or y < 1e-12: return
                    notes = notes + (seen(v, k, s),); a = sorted({x[len(p)] for x in P if x[:len(p)] == p}); w = np.array([max(r.x[ix[(q, k, p + (i,), notes)]], 0) for i in a]); w = w / w.sum() if w.sum() > 1e-9 else np.full(len(a), 1 / len(a))
                    for i, x in zip(a, w): F[i] += y * x; go(p + (i,), N.ro[i][1], notes, y * x)
                go((), O[q], (), N.b[q].max())
            each[c] += N.val(F[None], list(range(N.m)), caps[c]) - opt[c]
    v = r.x[z]; law = np.maximum(-r.ineqlin.marginals[len(load):], 0); assert abs(each.max() - v) < 1e-5, (each, v); assert abs(law.sum() - 1) < 1e-6 and abs(program(N, cases, T, law) - v) < 1e-5
    return v, each, nf
def spare(m, K):
    """Network of Theorem 8, part 5."""
    W = [("s", "s'", 1, 1, 1), ("s'", "b", K, m, 1)]
    for i in range(m): W += [(f"u{i}", f"o{i}", 1, m, 1), (f"o{i}", f"w{i}", 1, m, 1), (f"w{i}", "b", K, m, 1), (f"u{i}", "s", K, m, 2), (f"u{i}", "b", K, m, 5)]
    ix, ro, c, C, at = build(W); dem = np.zeros((m, len(ix)))
    for i in range(m): dem[i, ix[f"u{i}"]] = 1; dem[i, ix["b"]] = -1
    return Net(len(ix), ro, c, C, dem, 3.), [at[f"o{i}", f"w{i}"][0] for i in range(m)]
if __name__ == "__main__":
    want = {(2, 2, 1): 1.5, (2, 2, 2): 3, (2, 4, 1): 1.5, (2, 4, 2): 4.6, (3, 3, 1): 2}
    for m, K in ((2, 2), (2, 4), (3, 3)):
        N, Z = spare(m, K); T = 2 * K + 2
        for j in range(1, m + 1):
            S = [()] + [c for i in range(1, j + 1) for c in combinations(Z, i)]; v, each, n = program(N, S, T); assert abs(v - want.get((m, K, j), v)) < 1e-6; print(f"m = {m}, N = {K}, at most {j} closures: least worst loss {v:.3f}, reached by the replayed rule and proved by probabilities of the cases; {n} flow variables")
    r = np.random.default_rng(3); val = []
    for _ in range(8):
        n = 5; e = {(i, (i + 1) % n) for i in range(n)} | {((i + 1) % n, i) for i in range(n)} | {(0, 2), (3, 1)}; ro = sorted(e); dem = np.zeros((2, n)); dem[0, 0], dem[0, 3] = 1, -1; dem[1, 4], dem[1, 2] = .7, -.7
        N = Net(n, ro, r.uniform(1, 2, len(ro)), r.uniform(.4, 1.2, len(ro)), dem, 6.); T = int(N.D.max()) + 1; S = [()] + [c for i in (1, 2) for c in combinations(range(N.m), i)]; S = [()] + [S[i] for i in r.choice(np.arange(1, len(S)), 10, replace=False)]; v = program(N, S, T)[0]; assert program(N, S[1:2], T)[0] < 1e-6; val.append(v)
    print("8 random networks with 11 cases and two demands: the same, least worst loss", np.round(val, 2))
