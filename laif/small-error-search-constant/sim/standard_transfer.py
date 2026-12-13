"""Theorem 6 check (high precision, mpmath, object arrays): random m-query phase-oracle sequence,
conjugate-pair target, J-real layer stripping, forward rebuild of the bit-oracle circuit, and comparison of the
failure probabilities on a theta grid. Asserts agreement to 10^(-3 dps/8) and that every R is a reflection.
Usage: python standard_transfer.py 3,8,16 7 [digits, default 80]."""
import sys, numpy as np, mpmath as mp
mp.mp.dps = int(sys.argv[3]) if len(sys.argv) > 3 else 80
I, Z0 = mp.mpc(0, 1), mp.mpc(0)
A = lambda rows: np.array(rows, dtype=object)
v, vb = A([1, -I]), A([1, I])
P2, Pm2, P0 = np.outer(v, v) / 4, np.outer(vb, vb) / 4, A([[mp.mpf(1) / 2, 0], [0, mp.mpf(1) / 2]])
E2 = A([[1, 0], [0, 1]])
s2 = mp.sqrt(2); U0 = A([[1, I], [1, -I]]) / s2; U0i = A([[1, 1], [-I, I]]) / s2
nrm = lambda x: mp.sqrt(sum(abs(t) ** 2 for t in x))
cj = lambda X: np.vectorize(mp.conj, otypes=[object])(X)

def lmul_Ps(M):
    out = {}
    for n, X in M.items():
        for d, P in ((0, P0), (2, P2), (-2, Pm2)): out[n + d] = out.get(n + d, 0) + P @ X
    return out

def apply_free(M, K):
    D = (K - E2).T; Q = lmul_Ps(M); out = dict(M)
    for n, X in Q.items(): out[n] = out.get(n, 0) + X @ D
    return out

def phase_state(al, be):
    M = {1: np.outer(v / 2, A([1, 0])), -1: np.outer(vb / 2, A([1, 0]))}
    for a, b in zip(al, be):
        Dg = A([[1, 0], [0, mp.expj(b)]]); M = {n: Dg @ X for n, X in M.items()}
        Q = lmul_Ps(M); f = mp.expj(a) - 1
        M = {n: M.get(n, 0) + f * Q.get(n, 0) for n in set(M) | set(Q)}
    return M

def realv(x):
    r = U0i @ x; assert max(abs(mp.im(t)) for t in r) < mp.mpf(10) ** (-mp.mp.dps // 2); return [mp.re(t) for t in r]

def rot_to(g, h):
    if mp.sqrt(g[0] ** 2 + g[1] ** 2) < mp.mpf(10) ** (-mp.mp.dps // 2): return E2
    a = mp.atan2(h[1], h[0]) - mp.atan2(g[1], g[0]); return A([[mp.cos(a), -mp.sin(a)], [mp.sin(a), mp.cos(a)]])

def refl_to(b, t):
    n = [b[0] - t[0], b[1] - t[1]]; L = mp.sqrt(n[0] ** 2 + n[1] ** 2)
    if L < mp.mpf(10) ** (-mp.mp.dps // 2): return E2
    n = [n[0] / L, n[1] / L]; return A([[1 - 2 * n[0] ** 2, -2 * n[0] * n[1]], [-2 * n[0] * n[1], 1 - 2 * n[1] ** 2]])

def strip(M, m):
    ops = []
    for step in range(m):
        top = 2 * (m - step) + 1
        y = M[top][0]; z = v @ M[top - 2]
        K = U0 @ rot_to(realv(y / 2 + z / 4), realv(z / 4 - y / 2)) @ U0i
        chi = apply_free(M, K)
        assert all(max(abs(t) for t in chi[n].ravel()) < mp.mpf(10) ** (-mp.mp.dps // 2) for n in (top, top + 2) if n in chi)
        chi = {n: X for n, X in chi.items() if abs(n) <= top - 2}
        a, b = chi[top - 2][0], chi[top - 2][1]
        R = U0 @ refl_to(realv(b / I), realv(-a)) @ U0i
        M = {n: np.vstack([X[0], X[1] @ R.T]) for n, X in chi.items()}
        ops.append((K, R))
    return ops, M[1][0] * 2

def kron(X, Y): return np.kron(X, Y)

def forward(ops, a0, t):
    c, s = mp.cos(t), mp.sin(t); sv = A([c, s]); Ps = np.outer(sv, sv); psi = kron(sv, a0)
    Pu, Pt = A([[1, 0], [0, 0]]), A([[0, 0], [0, 1]])
    for K, R in reversed(ops):
        psi = (kron(Pu, E2) + kron(Pt, R)) @ psi
        Ki = cj(K).T                                   # K unitary
        psi = (kron(E2 - Ps, E2) + kron(Ps, Ki)) @ psi
    return abs(psi[0]) ** 2 + abs(psi[1]) ** 2

def phase_fail(al, be, t):
    c, s = mp.cos(t), mp.sin(t); sv = A([c, s]); Ps = np.outer(sv, sv); psi = A([c, s])
    for a, b in zip(al, be):
        psi = A([psi[0], mp.expj(b) * psi[1]]); psi = psi + (mp.expj(a) - 1) * (Ps @ psi)
    return abs(psi[0]) ** 2

if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[2]))
    for m in map(int, sys.argv[1].split(',')):
        al = [mp.mpf(x) for x in rng.uniform(0, 2 * np.pi, m)]; be = [mp.mpf(x) for x in rng.uniform(0, 2 * np.pi, m)]
        P = phase_state(al, be)
        M = {n: np.column_stack([P[n][:, 0], cj(P[-n][:, 0])]) / s2 for n in P}
        ops, a0 = strip(M, m)
        for K, R in ops:
            assert max(abs(t) for t in (R @ R - E2).ravel()) < 1e-30 and max(abs(t) for t in (R - cj(R).T).ravel()) < 1e-30
        err = max(abs(forward(ops, a0, t) - phase_fail(al, be, t)) for t in mp.linspace(0, mp.pi / 2, 41))
        print(f"m {m}: |a0| = {mp.nstr(nrm(a0), 25)}, max |fail_std - fail_phase| = {mp.nstr(err, 3)}", flush=True)
        assert err < mp.mpf(10) ** (-(mp.mp.dps * 3) // 8)
