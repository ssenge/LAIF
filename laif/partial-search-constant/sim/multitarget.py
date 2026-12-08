"""Partial search with several target items: t target blocks with tau targets each, output any target block.
(1) Global and local Grover steps on the symmetric state agree exactly with one-target partial search on
    N' = N/(t tau) items in K' = K/t blocks (amplitudes scaled by 1/sqrt(t tau)), for every word in G and L.
(2) Replication: small item i (block j, offset o) -> big items in blocks j t + r (r < t), offsets o tau + q (q < tau);
    the big oracle of the image input is the small oracle composed with this map, so one small query simulates one big query.
(3) Unreduced Gram SDP (phase oracle with null index): optimal average success of the big problem at T queries
    against the one-target problem, small instances.
usage: multitarget.py selftest"""
import os, sys, itertools
for _v in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ[_v] = "1"
import numpy as np

def grover_word(N, K, targets, word):
    """apply a word over {G, L} (oracle then global or blockwise inversion about the mean) to the uniform state"""
    b = N // K; psi = np.full(N, 1 / np.sqrt(N)); sgn = np.ones(N); sgn[list(targets)] = -1
    for w in word:
        psi = sgn * psi
        if w == "G": psi = 2 * psi.mean() - psi
        else: m = psi.reshape(K, b).mean(axis=1); psi = 2 * np.repeat(m, b) - psi
    return psi

def check_words(N, K, t, tau, L=7):
    b = N // K; Np, Kp = N // (t * tau), K // t; bp = Np // Kp; rng = np.random.default_rng(0)
    for blocks in [range(t), rng.choice(K, t, replace=False)]:
        tg = [B * b + o for B in blocks for o in rng.choice(b, tau, replace=False)]
        for n in range(1, L + 1):
            for word in itertools.product("GL", repeat=n):
                big = grover_word(N, K, tg, word); small = grover_word(Np, Kp, [0], word)
                tb = set(blocks); pb = sum(big[i] ** 2 for i in range(N) if i // b in tb)
                ps = sum(small[i] ** 2 for i in range(bp))
                assert abs(pb - ps) < 1e-12, (word, pb, ps)
                assert abs(big[tg[0]] - small[0] / np.sqrt(t * tau)) < 1e-12

def rep(i, Np, Kp, t, tau):
    bp = Np // Kp; j, o = divmod(i, bp); b = bp * tau
    return [(j * t + r) * b + o * tau + q for r in range(t) for q in range(tau)]

def check_replication(Np, Kp, t, tau):
    N = Np * t * tau; b = N // (Kp * t); pre = {}
    for i in range(Np):
        for y in rep(i, Np, Kp, t, tau): assert y not in pre; pre[y] = i
    assert len(pre) == N
    for x in range(Np):
        tg = set(rep(x, Np, Kp, t, tau)); blocks = {y // b for y in tg}
        assert len(blocks) == t and all(sum(1 for y in tg if y // b == B) == tau for B in blocks)
        assert all((y in tg) == (pre[y] == x) for y in range(N))          # oracle pulls back
        assert all(B // t == x // (Np // Kp) for B in blocks)             # every target block names the small block

def sdp_success(N, K, inputs, T):
    """max average success, unreduced Gram SDP; inputs = list of target sets, answers = blocks containing a target"""
    import cvxpy as cp
    b = N // K; n = len(inputs); M = np.ones((n, n)); cons = []
    E = [np.array([[-1.0 if i in X else 1.0 for i in range(N)]]) for X in inputs]
    for _ in range(T):
        G = [cp.Variable((n, n), PSD=True) for _ in range(N + 1)]; cons.append(M == sum(G))
        M = G[N] + sum(cp.multiply(np.array([[E[p][0, i] * E[q][0, i] for q in range(n)] for p in range(n)]), G[i]) for i in range(N))
    Lz = [cp.Variable((n, n), PSD=True) for _ in range(K)]; cons.append(M == sum(Lz))
    obj = sum(Lz[z][p, p] for p, X in enumerate(inputs) for z in {i // b for i in X}) / n
    prob = cp.Problem(cp.Maximize(obj), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=500)
    assert prob.status in ("optimal", "optimal_inaccurate"), prob.status
    return prob.value

def check_sdp(N, K, t, tau, T):
    b = N // K; Np, Kp = N // (t * tau), K // t; bp = Np // Kp
    big = [set(B * b + o for B, os_ in zip(Bs, Os) for o in os_)
           for Bs in itertools.combinations(range(K), t)
           for Os in itertools.product(itertools.combinations(range(b), tau), repeat=t)]
    small = [{x} for x in range(Np)]
    vb, vs = sdp_success(N, K, big, T), sdp_success(Np, Kp, small, T)
    print(f"N={N} K={K} t={t} tau={tau} T={T}: big {vb:.6f}  one-target N'={Np} K'={Kp} {vs:.6f}", flush=True)
    assert vb <= vs + 3e-4      # reduction: never easier; the unreduced program is solved to about 1e-4 only
    return vb, vs

if __name__ == "__main__" and sys.argv[1:] == ["selftest"]:
    for N, K, t, tau in [(24, 4, 2, 1), (24, 4, 2, 2), (36, 6, 3, 1), (48, 4, 2, 3), (32, 8, 4, 2)]:
        check_words(N, K, t, tau)
    for Np, Kp, t, tau in [(6, 2, 2, 1), (9, 3, 2, 2), (8, 4, 3, 2)]:
        check_replication(Np, Kp, t, tau)
    for N, K, t, tau, T in [(8, 2, 1, 2, 1), (8, 2, 1, 2, 2), (12, 4, 2, 1, 1)]:   # (12, 4, 2, 1, 1): 54 inputs, about 20 min
        check_sdp(N, K, t, tau, T)
    print("selftest ok")
