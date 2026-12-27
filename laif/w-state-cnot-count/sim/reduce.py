"""Checks of the spin-network lower bound (README.md, Theorem 1).
A circuit with C CNOTs on n lines = binary spins (two per CNOT), 2x2 matrices on edges, weights on spins, a 2x2 matrix per leg.
(a) numeric: every reduction step of the proof is an identity of the contracted tensors (random complex gates);
(b) combinatorial: for EVERY skeleton with 2n-4 CNOTs the reduction ends in 'product', which no W-type state allows.
python reduce.py            -> (a), and (b) exhaustively for n=3,4,5 (first pair 0-1), random samples for n=6..9"""
import itertools, sys
import numpy as np
H = np.array([[1, 1], [1, -1]]) / 2 ** .5; CZ = np.array([[1, 1], [1, -1]], complex)

class Net:
    """w[v] weight, e[frozenset(u,v)] = (u, v, M[xu,xv]), leg[j] = (v, L[y,xv]); parallel edges merge entrywise."""
    def __init__(s): s.w, s.e, s.leg = {}, {}, {}
    def edge(s, u, v, M):
        if u == v: s.w[u] = s.w[u] * np.diag(M); return
        k = frozenset((u, v))
        if k in s.e:
            a, b, N = s.e[k]; s.e[k] = (a, b, N * (M if a == u else M.T))
        else: s.e[k] = (u, v, M)
    def nb(s, v): return [next(iter(k - {v})) for k in s.e if v in k]
    def mat(s, u, v):
        a, b, M = s.e[frozenset((u, v))]; return M if a == u else M.T
    def drop(s, v):
        for k in [k for k in s.e if v in k]: del s.e[k]
        del s.w[v]
    def fix(s, v, x):                      # delete spin v by setting it to x
        f = s.w[v][x]
        for u in s.nb(v): s.w[u] = s.w[u] * s.mat(v, u)[x]
        s.drop(v); u = next(iter(s.w), None)
        if u is not None: s.w[u] = s.w[u] * f
    def comp(s, v, without=None):
        seen, st = {v}, [v]
        while st:
            for u in s.nb(st.pop()):
                if u not in seen and u != without: seen.add(u); st.append(u)
        return seen
    def beta(s): return len(s.e) - len(s.w) + 1
    def tensor(s):
        vs = sorted(s.w); ix = {v: i for i, v in enumerate(vs)}; args = []
        for v in vs: args += [s.w[v], [ix[v]]]
        for a, b, M in s.e.values(): args += [M, [ix[a], ix[b]]]
        js = sorted(s.leg)
        for t, j in enumerate(js): v, L = s.leg[j]; args += [L, [len(vs) + t, ix[v]]]
        return np.einsum(*args, [len(vs) + t for t in range(len(js))], optimize="greedy")

def circuit_net(n, skel, gate):
    """pairs (control, target); H on the target is absorbed. Returns the net, or None if some line has no CNOT."""
    N = Net(); last = [None] * n; m = [gate()[:, 0] for _ in range(n)]
    for c, (a, b) in enumerate(skel):
        for q, v in ((a, 2 * c), (b, 2 * c + 1)):
            g = m[q] if q == a else H @ m[q]
            if last[q] is None: N.w[v] = g + 0j
            else: N.w[v] = np.ones(2, complex); N.edge(v, last[q], g)
            last[q] = v; m[q] = gate() if q == a else gate() @ H
        N.edge(2 * c, 2 * c + 1, CZ)
    if None in last: return None
    N.leg = {q: (last[q], m[q]) for q in range(n)}
    return N

def rk1(T):                                # is the tensor a product across some bipartition?
    n = T.ndim
    for r in range(1, n // 2 + 1):
        for A in itertools.combinations(range(n), r):
            s = np.linalg.svd(np.moveaxis(T, A, range(r)).reshape(2 ** r, -1), compute_uv=False)
            if s[1] < 1e-9 * s[0]: return True
    return False

def reduce_net(N, test=False, rng=None):
    """Follow the proof. True = 'the tensor (or both its fixings) is a product' while >= 2 legs are left."""
    while True:
        if len(N.comp(next(iter(N.w)))) < len(N.w):             # legs in two components, or a scalar component
            C = N.comp(N.leg[min(N.leg)][0])
            if any(v not in C for v, _ in N.leg.values()):
                if test: assert rk1(N.tensor())
                return True
            for v in [v for v in N.w if v not in C]: N.drop(v)  # nonzero scalar dropped
            continue
        T = N.tensor() if test else None
        if len(N.leg) == 2: return False                        # base case, no contradiction left
        own = {}
        for j, (v, _) in N.leg.items(): own.setdefault(v, []).append(j)
        two = [v for v in own if len(own[v]) > 1]
        if two:
            if test:
                j = own[two[0]][0]; L = N.leg[j][1]
                for x in (0, 1): assert rk1(np.tensordot(np.linalg.inv(L)[x], T, (0, sorted(N.leg).index(j))))
            return True
        # sum out spins of degree 1 (beta unchanged)
        v = next((v for v in N.w if len(N.nb(v)) == 1), None)
        if v is not None:
            u = N.nb(v)[0]; M = N.mat(v, u)
            if v in own: j = own[v][0]; N.leg[j] = (u, N.leg[j][1] @ (N.w[v][:, None] * M))
            else: N.w[u] = N.w[u] * (N.w[v] @ M)
            N.drop(v)
            if test: assert np.allclose(N.tensor(), T)
            continue
        # fix the spin of a leg; hidden parts hanging only on v are covered because beta(kept part) <= beta - 1 or they fold
        j = min(N.leg); v, L = N.leg[j]; b = N.beta(); x = int(rng.integers(2)) if test else 0
        others = [u for i, (u, _) in N.leg.items() if i != j]; C = N.comp(others[0], without=v)
        if all(u in C for u in others) and sum(u in C for u in N.nb(v)) == 1:   # fold hidden parts into w[v]
            S = Net(); hid = [u for u in N.w if u not in C and u != v]
            for u in hid: S.w[u] = N.w[u]
            S.w[v] = N.w[v]
            for k, t in N.e.items():
                if k <= set(hid) | {v}: S.e[k] = t
            S.leg = {0: (v, np.eye(2))}; N.w[v] = S.tensor()
            for u in hid: N.drop(u)
            if test: assert np.allclose(N.tensor(), T)
            assert N.beta() <= b; continue
        ax = sorted(N.leg).index(j); del N.leg[j]; N.fix(v, x)
        if test: assert np.allclose(N.tensor(), np.tensordot(np.linalg.inv(L)[x], T, (0, ax)))
        if all(u in C for u in others):
            K = Net(); K.w = {u: 0 for u in C}; K.e = {k: 0 for k in N.e if k <= C}
            assert K.beta() <= b - 1

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    def U():
        q, _ = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))); return q
    # circuit_net equals a direct state-vector simulation
    for _ in range(20):
        n, sk, rec = 4, [tuple(rng.permutation(4)[:2]) for _ in range(5)], []
        N = circuit_net(n, sk, lambda: rec.append(U()) or rec[-1])
        if N is None: continue
        it = iter(rec); psi = np.array(1 + 0j)
        for q in range(n): psi = np.multiply.outer(psi, next(it)[:, 0])
        ap = lambda g, q, p: np.moveaxis(np.tensordot(g, p, (1, q)), 0, q)
        for a, b in sk:
            p = psi.copy(); i = [slice(None)] * n; i[a] = 1; p[tuple(i)] = np.flip(psi[tuple(i)], b if b < a else b - 1)
            psi = ap(next(it), b, ap(next(it), a, p)) if False else p
            ga, gb = next(it), next(it); psi = ap(gb, b, ap(ga, a, psi))
        assert np.allclose(N.tensor(), psi)
    print("net = circuit: ok", flush=True)
    done = 0
    for n in (3, 4, 5):
        for _ in range(150):
            sk = [tuple(rng.permutation(n)[:2]) for _ in range(2 * n - 4)]
            N = circuit_net(n, sk, U)
            if N is not None: assert reduce_net(N, True, rng); done += 1
    print("numeric reductions checked:", done, flush=True)
    I = lambda: np.eye(2)
    for n in (3, 4, 5):
        pairs = list(itertools.combinations(range(n), 2)); tot = 0
        for s in itertools.product(pairs, repeat=2 * n - 5):
            N = circuit_net(n, ((0, 1),) + s, I)
            if N is not None: assert reduce_net(N); tot += 1
        print("n=%d: all %d skeletons with %d CNOTs using every qubit are excluded" % (n, tot, 2 * n - 4), flush=True)
    for n in (6, 7, 8, 9):
        tot = 0
        for _ in range(3000):
            N = circuit_net(n, [tuple(rng.permutation(n)[:2]) for _ in range(2 * n - 4)], I)
            if N is not None: assert reduce_net(N); tot += 1
        print("n=%d: %d sampled skeletons with %d CNOTs excluded" % (n, tot, 2 * n - 4), flush=True)
    # the known 2n-3 chain is NOT excluded
    for n in range(3, 10):
        sk = [(0, 1)] + [p for i in range(1, n - 1) for p in ((i, i + 1), (i + 1, i))]
        assert len(sk) == 2 * n - 3 and not reduce_net(circuit_net(n, sk, I))
    print("chain with 2n-3 passes: ok")
