"""Both projectors black-box: K is chosen as a reflection of the real plane V (Hermitian unitary, one controlled
reflection query about |s>) instead of a rotation. Checks the rebuilt circuit reproduces both the Pi-measurement
probability ||<u|M||^2 and the P-measurement probability ||<s|M||^2 of the phase sequence."""
import sys, numpy as np, mpmath as mp
import standard_transfer as T
mp.mp.dps = 90; A = T.A

def refl_to(g, h):
    return T.refl_to(g, h)            # real Householder, maps g -> h (identity if equal)

def strip_both(M, m):
    ops = []
    for step in range(m):
        top = 2 * (m - step) + 1
        y = M[top][0]; z = T.v @ M[top - 2]
        K = T.U0 @ refl_to(T.realv(y / 2 + z / 4), T.realv(z / 4 - y / 2)) @ T.U0i
        chi = T.apply_free(M, K)
        res = max([max(abs(t) for t in chi[n].ravel()) for n in (top, top + 2) if n in chi] + [0]); assert res < mp.mpf(10) ** -40, (m, step, mp.nstr(res, 5))
        chi = {n: X for n, X in chi.items() if abs(n) <= top - 2}
        a, b = chi[top - 2][0], chi[top - 2][1]
        R = T.U0 @ T.refl_to(T.realv(b / T.I), T.realv(-a)) @ T.U0i
        M = {n: np.vstack([X[0], X[1] @ R.T]) for n, X in chi.items()}
        ops.append((K, R))
    return ops, M[1][0] * 2

def probs_std(ops, a0, t):
    c, s = mp.cos(t), mp.sin(t); sv = A([c, s]); Ps = np.outer(sv, sv); psi = np.kron(sv, a0)
    Pu, Pt = A([[1, 0], [0, 0]]), A([[0, 0], [0, 1]])
    for K, R in reversed(ops):
        psi = (np.kron(Pu, T.E2) + np.kron(Pt, R)) @ psi
        psi = (np.kron(T.E2 - Ps, T.E2) + np.kron(Ps, T.cj(K).T)) @ psi
    pu = abs(psi[0]) ** 2 + abs(psi[1]) ** 2
    ps = abs(c * psi[0] + s * psi[2]) ** 2 + abs(c * psi[1] + s * psi[3]) ** 2
    return pu, ps

def probs_phase(al, be, t):
    c, s = mp.cos(t), mp.sin(t); sv = A([c, s]); Ps = np.outer(sv, sv); psi = A([c, s])
    for a, b in zip(al, be):
        psi = A([psi[0], mp.expj(b) * psi[1]]); psi = psi + (mp.expj(a) - 1) * (Ps @ psi)
    return abs(psi[0]) ** 2, abs(c * psi[0] + s * psi[1]) ** 2

if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[2]))
    for m in map(int, sys.argv[1].split(',')):
        al = [mp.mpf(x) for x in rng.uniform(0, 2 * np.pi, m)]; be = [mp.mpf(x) for x in rng.uniform(0, 2 * np.pi, m)]
        P = T.phase_state(al, be)
        M = {n: np.column_stack([P[n][:, 0], T.cj(P[-n][:, 0])]) / T.s2 for n in P}
        ops, a0 = strip_both(M, m)
        for K, R in ops:
            for X in (K, R):
                assert max(abs(t) for t in (X @ X - T.E2).ravel()) < 1e-40 and max(abs(t) for t in (X - T.cj(X).T).ravel()) < 1e-40
        err = max(max(abs(p - q) for p, q in zip(probs_std(ops, a0, t), probs_phase(al, be, t))) for t in mp.linspace(0, mp.pi / 2, 31))
        print(f"m {m}: K and R all Hermitian unitaries; max prob error (Pi and P measurement) {mp.nstr(err, 3)}", flush=True)
        assert err < 1e-40
