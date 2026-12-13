"""Exact check of the trajectory-level tangent step in the proof of [1, Lemma G.1] (eq. (64)).

For a fixed pair (M, phi), a policy pi and fresh trajectories, eq. (64) uses
  -log E_traj prod_h Z_h  >=  (1/2) sum_h E_{d_h} D_H^2(M_h(phi(x), a), phi#M*_obs,h(x, a)),
with Z_h = sqrt(M_h(r_h, phi(x_{h+1}) | phi(x_h), a_h) / phi#M*_obs,h(r_h, phi(x_{h+1}) | x_h, a_h)), by factorizing the
expectation over steps. Each step alone satisfies -log E Z_h >= (1/2) E D_H^2 ([1, Lemma G.3]); within a trajectory
x_{h+1} is the next context, so the factors are dependent. This script computes both sides exactly.
"""
import numpy as np

def setup(rng, S, K, A, H):
    X = S * K
    lat = np.repeat(np.arange(S), K)
    psi = rng.dirichlet(np.ones(K) * 0.5, size=S)
    P = rng.dirichlet(np.ones(S) * 0.3, size=(H, S, A))
    rb = rng.random((H, S, A))
    d0 = rng.dirichlet(np.ones(S))
    phi = rng.integers(0, S, X)
    Mj = rng.dirichlet(np.ones(2 * S) * 0.3, size=(H, S, A)).reshape(H, S, A, 2, S)
    pi = rng.dirichlet(np.ones(A), size=(H, X))
    return X, lat, psi, P, rb, d0, phi, Mj, pi

def sides(S, K, A, H, X, lat, psi, P, rb, d0, phi, Mj, pi):
    em = psi[lat, np.arange(X) % K]                     # psi(x | lat(x))
    G = np.zeros((S, S)); np.add.at(G, (lat, phi), em)  # Gamma_phi(s'' | s')
    w = d0[lat] * em                                    # weighted occupancy, weight prod_{k<h} Z_k
    d = w.copy()                                        # plain occupancy
    rhs = 0.0
    for h in range(H):
        wn, dn = np.zeros(X), np.zeros(X)
        for x in range(X):
            for a in range(A):
                s = lat[x]
                push = np.outer([1 - rb[h, s, a], rb[h, s, a]], P[h, s, a] @ G)   # law of (r, phi(x'))
                m = Mj[h, phi[x], a]
                rhs += 0.5 * d[x] * pi[h, x, a] * ((np.sqrt(push) - np.sqrt(m)) ** 2).sum()
                for xp in range(X):
                    q = P[h, s, a, lat[xp]] * em[xp]                                # P(x' | x, a)
                    if q == 0:
                        continue
                    for r in range(2):
                        pr = (1 - rb[h, s, a]) if r == 0 else rb[h, s, a]
                        if pr == 0 or push[r, phi[xp]] == 0:
                            continue
                        z = np.sqrt(m[r, phi[xp]] / push[r, phi[xp]])
                        wn[xp] += w[x] * pi[h, x, a] * pr * q * z
                        dn[xp] += d[x] * pi[h, x, a] * pr * q
        w, d = wn, dn
    lhs = -np.log(w.sum())
    return lhs, rhs

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    worst = (np.inf, None)
    for t in range(400):
        S, K, A, H = 3, 2, 2, int(rng.integers(2, 4))
        inst = setup(rng, S, K, A, H)
        lhs, rhs = sides(S, K, A, H, *inst)
        if lhs / rhs < worst[0]:
            worst = (lhs / rhs, (S, K, A, H, inst))
    # H = 1: the single-step inequality of [1, Lemma G.3] must hold
    for t in range(200):
        inst = setup(rng, 3, 2, 2, 1)
        lhs, rhs = sides(3, 2, 2, 1, *inst)
        assert lhs >= rhs - 1e-12
    print("H = 1: inequality holds on 200 instances")
    print("H in {2, 3}: min over 400 instances of lhs/rhs = %.3f" % worst[0])
    # targeted instance: M underpredicts a branch at step 1 and is fully wrong there at step 2 (phi = phi*, A = 1)
    S, K, A, H, p, eps = 4, 1, 1, 2, 0.2, 1e-9
    X, lat, psi = S, np.arange(S), np.ones((S, 1))
    P = np.zeros((H, S, A, S)); rb = np.zeros((H, S, A)); d0 = np.eye(S)[0]; phi = np.arange(S)
    P[0, 0, 0] = [0, p, 1 - p, 0]                       # s0 -> B (state 1) w.p. p, G (state 2) otherwise
    P[1, 1, 0] = [0, 0, 0, 1]; P[1, 2, 0] = [0, 0, 1, 0]; P[:, 3, 0, 3] = 1; P[0, 1:3, 0] = np.eye(S)[1:3]
    P[1, 0, 0, 0] = 1
    Mj = np.zeros((H, S, A, 2, S))
    for h in range(H):
        for s in range(S):
            Mj[h, s, 0, 0] = P[h, s, 0]                 # exact model with zero reward ...
    Mj[0, 0, 0, 0] = [0, eps, 1 - eps, 0]               # ... except: B underpredicted at step 1
    Mj[1, 1, 0, 0] = [1, 0, 0, 0]                       # ... and disjoint prediction at B at step 2
    pi = np.ones((H, X, A))
    lhs, rhs = sides(S, K, A, H, X, lat, psi, P, rb, d0, phi, Mj, pi)
    print("targeted instance (p = %.1f): lhs = %.4f, rhs = %.4f, ratio = %.3f" % (p, lhs, rhs, lhs / rhs))
    assert lhs / rhs < 0.5
    print("violation of the trajectory-level step found (ratio < 1)")
