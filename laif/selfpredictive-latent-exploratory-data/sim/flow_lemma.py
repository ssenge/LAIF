"""Check Lemma F on random decodable latent MDPs (exact computation, no sampling).

For a decoder phi, a latent model M (initial law, joint law of (r, s') per (s, a)) and any observation policy pi,
with q_h the law of (phi(x_h), a_h) under pi and pibar_h(a|s) = q_h(s, a)/q_h(s):
  |J_obs(pi) - J_M(pibar)| <= sum_h (e_h + delta_h),  delta_{h+1} <= delta_h + e_h,  delta_0 = e_init,
where e_h = E_{d^pi_h} TV(M_h(phi(x), a), phi#M*_obs,h(x, a)) on the joint (r, s') law.
"""
import numpy as np

def tv(p, q):
    return 0.5 * np.abs(p - q).sum()

def instance(rng, S, K, A, H, noise):
    X = S * K
    lat = np.repeat(np.arange(S), K)                      # true latent of each observation
    psi = rng.dirichlet(np.ones(K), size=S)               # emission psi(k | s)
    P = rng.dirichlet(np.ones(S), size=(H, S, A))         # true latent kernel
    rb = rng.random((H, S, A))                            # mean of Bernoulli reward
    d0 = rng.dirichlet(np.ones(S))
    phi = lat.copy()                                      # decoder: phi* with random corruptions
    bad = rng.random(X) < noise
    phi[bad] = rng.integers(0, S, bad.sum())
    Gam = np.zeros((S, S))                                # Gamma_phi(s'' | s')
    for x in range(X):
        Gam[lat[x], phi[x]] += psi[lat[x], x % K]
    # latent model: joint law over (r in {0,1}, s'') per (h, s, a); random, or close to a pushforward
    Mj = rng.dirichlet(np.ones(2 * S), size=(H, S, A)).reshape(H, S, A, 2, S)
    M0 = rng.dirichlet(np.ones(S))
    pi = rng.dirichlet(np.ones(A), size=(H, X))           # observation policy pi_h(a | x)
    return dict(X=X, lat=lat, psi=psi, P=P, rb=rb, d0=d0, phi=phi, Gam=Gam, Mj=Mj, M0=M0, pi=pi, S=S, K=K, A=A, H=H)

def check(I):
    X, lat, psi, P, rb, d0, phi, Gam, Mj, M0, pi = (I[k] for k in "X lat psi P rb d0 phi Gam Mj M0 pi".split())
    S, K, A, H = I["S"], I["K"], I["A"], I["H"]
    dx = d0[lat] * psi[lat, np.arange(X) % K]              # law of x_1
    e_init = tv(M0, np.bincount(phi, weights=dx, minlength=S))
    J_obs, e = 0.0, []
    q_list = []
    for h in range(H):
        d = dx[:, None] * pi[h]                           # d^pi_h(x, a)
        J_obs += (d * rb[h][lat]).sum()
        eh = 0.0
        for x in range(X):
            for a in range(A):
                push = np.outer([1 - rb[h, lat[x], a], rb[h, lat[x], a]], P[h, lat[x], a] @ Gam)
                eh += d[x, a] * tv(Mj[h, phi[x], a], push)
        e.append(eh)
        q = np.zeros((S, A))
        np.add.at(q, phi, d)
        q_list.append(q)
        nxt_lat = np.einsum("xa,xas->s", d, P[h][lat])    # law of next true latent
        dx = nxt_lat[lat] * psi[lat, np.arange(X) % K]
    # value of pibar in M
    J_M, qs = 0.0, M0.copy()
    deltas = []
    for h in range(H):
        q = q_list[h]
        pibar = np.where(q.sum(1, keepdims=True) > 0, q / np.maximum(q.sum(1, keepdims=True), 1e-300), 1.0 / A)
        qh = qs[:, None] * pibar
        deltas.append(tv(qh.ravel(), q.ravel()))
        J_M += (qh * Mj[h][:, :, 1, :].sum(-1)).sum()
        qs = np.einsum("sa,sat->t", qh, Mj[h].sum(2))
    e = np.array(e)
    dbound = e_init + np.concatenate([[0.0], np.cumsum(e)[:-1]])
    assert np.all(np.array(deltas) <= dbound + 1e-12), (deltas, dbound)
    bound = (e + dbound).sum()
    gap = abs(J_obs - J_M)
    assert gap <= bound + 1e-12, (gap, bound)
    return gap, bound

def exact_case(rng):
    """phi = phi*, M = true latent model: e = 0 and J_obs(pi) = J_M(pibar) exactly (non-vacuity of the identity)."""
    I = instance(rng, 4, 3, 2, 4, 0.0)
    H, S, A = I["H"], I["S"], I["A"]
    for h in range(H):
        for s in range(S):
            for a in range(A):
                I["Mj"][h, s, a] = np.outer([1 - I["rb"][h, s, a], I["rb"][h, s, a]], I["P"][h, s, a] @ I["Gam"])
    I["M0"] = I["d0"]
    gap, bound = check(I)
    assert bound < 1e-12 and gap < 1e-12
    return gap

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    ratios = []
    for t in range(300):
        S, K, A, H = rng.integers(2, 6), rng.integers(1, 4), rng.integers(2, 4), rng.integers(1, 7)
        gap, bound = check(instance(rng, S, K, A, H, rng.random()))
        ratios.append(gap / bound)
    print("300 random instances: max gap/bound = %.3f, median %.3f" % (max(ratios), np.median(ratios)))
    print("exact case gap = %.1e" % exact_case(rng))
    print("ok")
