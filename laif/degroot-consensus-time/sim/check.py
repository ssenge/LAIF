"""Checks of Lemmas 1 to 3 of proofs/PROOFS.md: one-ring inequalities with exact generators, and a simulation."""
import numpy as np
rng = np.random.default_rng(1)


def graph(kind):
    if kind == 'cycle':
        n = 40; e = [(i, (i+1) % n) for i in range(n)]
    if kind == 'path+tree':   # path 0..29, binary tree with 15 vertices hanging at vertex 15
        n = 45; e = [(i, i+1) for i in range(29)]+[(15, 30)]+[(30+(j-1)//2, 30+j) for j in range(1, 15)]
    if kind == 'bintree':
        n = 63; e = [((j-1)//2, j) for j in range(1, n)]
    if kind == 'expander':    # random simple cubic graph
        n = 40
        while True:
            A = np.zeros((n, n))
            for _ in range(3):
                p = rng.permutation(n)
                for i in range(0, n, 2):
                    A[p[i], p[i+1]] = A[p[i+1], p[i]] = 1
            if (A.sum(0) == 3).all():
                return A
    A = np.zeros((n, n))
    for i, j in e:
        A[i, j] = A[j, i] = 1
    return A


for kind in ['cycle', 'path+tree', 'bintree', 'expander']:
    A = graph(kind); n = len(A); I = np.eye(n)
    assert np.linalg.matrix_power(A+I, n).min() > 0   # connected
    pi = A.sum(1); D = pi.max(); P = A/pi[:, None]; L = I-P
    s = np.sqrt(pi)
    lam, Q = np.linalg.eigh(s[:, None]*L/s[None, :]); lam = np.maximum(lam, 0)
    heat = lambda r: (Q*np.exp(-r*lam))@Q.T*s[None, :]/s[:, None]
    for t in [36, 100, 1000, 10000]:                  # Lemma 1
        G = np.linalg.inv(I/t+L)
        assert (np.diag(G)/pi).max() <= 3*t**.5+2*t/n <= t
    # Lemma 2: one-ring bound, H <= Gamma, and hitting of Q <= 16K/t (also with the sharper constant 1)
    hit = []; t = 400.; G = np.linalg.inv(I/t+L); K = 3*t**.5+2*t/n; Gam = (np.diag(G)/pi).max()
    for rep in range(20):
        m = np.zeros(n); m[rng.integers(n)] = 1; T = 0; first = None; H = m@(G@(m/pi))
        while T < t:
            T += rng.exponential(1/n); v = rng.integers(n); q = m/pi
            bd = -pi[v]*q[v]**2+2/t*m[v]*(G@q)[v]
            m = m+m[v]*P[v]-m[v]*I[v]; H2 = m@(G@(m/pi))
            assert H2-H <= bd+1e-9 and H2 <= Gam+1e-9
            H = H2
            if first is None and (m*m/pi).sum() <= K/t:
                first = T
        assert first is not None; hit.append(first)
    # Lemma 3: generator of exp(lambda M + 16 D lambda^2 V) with the exact jumps
    worst = -9
    for rep in range(3000):
        q = rng.random(n)**rng.choice([1, 8, 40]); w = heat(rng.choice([0, .1, 1, 10, 100]))@q
        g = [rng.random(n), (rng.random(n) < .5)*1., (Q[:, -1]/s > 0)*1.,   # third: parity pattern
             heat(rng.choice([1, 10]))@(rng.random(n) < .5)][rep % 4]
        g = g-rng.random(); C = 16*D
        la = rng.choice([-1, 1])*rng.choice([1, .3, .01])/(16*D*q.max())
        Lw = L@w; l = L@g; k = w*g; V = k@(pi*(L@k))
        dr = la*(pi*Lw)@g+C*la**2*2*((g*Lw*pi)@(L@k))
        for v in range(n):
            k2 = k.copy(); k2[v] -= w[v]*l[v]
            dr += np.expm1(-la*pi[v]*w[v]*l[v]+C*la**2*(k2@(pi*(L@k2))-V))
        bound = 280*D*la**2*(w@(pi*Lw))
        assert dr <= bound+1e-10, (kind, dr, bound)
        if bound > 1e-9:
            worst = max(worst, dr/bound)
    print(kind, 'last first time with Q<=K/t:', round(max(hit), 1), 'of', t, '| generator/bound max', round(worst, 3), flush=True)
