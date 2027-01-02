"""Checks every step of PROOFS.md on small random reversible chains (names as in PROOFS.md)."""
import os
os.environ["OMP_NUM_THREADS"] = os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
import numpy as np
rng = np.random.default_rng(512)
KAP = 4/3*np.sqrt(2/3); TOL = 1e-7

def chain(n):
    while True:
        sp = rng.choice([0, 1, 3])
        w = np.exp(sp*rng.normal(size=(n, n)))*(rng.random((n, n)) < rng.choice([.5, 1.]))
        w = np.triu(w, 1); w = w+w.T
        if rng.random() < .5: w += np.diag(np.exp(sp*rng.normal(size=n)))   # holding
        if (w.sum(1) > 0).all() and (np.linalg.matrix_power((w > 0)+np.eye(n), n) > 0).all():
            return w/w.sum(1, keepdims=True), w.sum(1)/w.sum()

def hit(L, k, D):
    """w -> P_w(hit D before an independent exponential time of rate k)"""
    A = k*np.eye(len(L))-L; A[D] = 0; A[D, D] = 1
    b = np.zeros(len(L)); b[D] = 1
    return np.linalg.solve(A, b)

def run(n, lam):
    P, pi = chain(n); I = np.eye(n); L = P-I
    LL = np.kron(L, I)+lam*np.kron(I, L); pp = np.kron(pi, pi)
    diag = np.arange(n)*(n+1); X, Y = np.divmod(np.arange(n*n), n)
    # exact probabilities, no clock: good = P(Mgood<=Mbad), strict = P(Mgood<Mbad)
    good = strict = 0
    for z in range(n):
        bad = np.where((X == z) | (Y == z))[0]
        A = LL.copy(); b = np.zeros(n*n)
        A[bad] = 0; A[bad, bad] = 1; A[diag] = 0; A[diag, diag] = 1; b[diag] = 1
        g = pp@np.linalg.solve(A, b); good += pi[z]*g; strict += pi[z]*(g-pi[z]**2)
    assert good >= 1/8-TOL
    a = lambda t: np.array([pi@hit(L, 1/t, [z]) for z in range(n)])
    bar = lambda t: pi@a(t)
    ts = list(np.exp(rng.uniform(-3, 4, 2)))
    if pi@pi < 3/8-1e-3:                           # the t of the proof
        lo, hi = 1e-6, 1e6
        for _ in range(70):
            mid = np.sqrt(lo*hi); lo, hi = (mid, hi) if bar(mid) < 3/8 else (lo, mid)
        ts.append(lo); assert abs(bar(lo)-3/8) < 1e-6 and strict >= 1/8-TOL
    for t in ts:
        az = a(t); ab = pi@az; h = hit(LL, 1/t, diag); q = pp@h
        mid = sum(pi[z]*(pi@hit(L, 1/((1+lam)*t), [z])) for z in range(n))
        assert q >= mid-TOL and mid >= ab-TOL                                  # Lemma 1
        p = np.array([hit(L, 1/t, [z]) for z in range(n)]).T                   # p[m,z]
        assert np.allclose(p@(pi/az), 1, atol=1e-6)                            # Lemma 2
        phi = h/t-LL@h; off = np.setdiff1d(np.arange(n*n), diag)
        assert abs(phi[off]).max() < TOL and phi[diag].min() >= 1/t-TOL        # Lemma 3
        assert abs(t*(pi**2@phi[diag])-q) < TOL
        EK = 0
        for z in range(n):
            ok = np.where((X != z) & (Y != z))[0]
            EKz = pp[ok]@np.linalg.solve(np.eye(len(ok))/t-LL[np.ix_(ok, ok)], phi[ok])
            assert EKz >= t*np.sum(pi**2*phi[diag]*(1-p[:, z])**2)-TOL         # Lemma 4
            EK += pi[z]*EKz
        assert strict >= EK-TOL                                                # Lemma 3
        assert ((1-p)**2@pi).min() >= 1-KAP*np.sqrt(ab)-TOL                    # Lemma 5
        assert EK >= q*(1-KAP*np.sqrt(ab))-TOL
    return good, len(ts) == 3
res = {}
for lam in (1., .3, 0.):
    r = [run(int(rng.integers(2, 8)), lam) for _ in range(400)]
    print(f"speed_Y={lam}: 400 chains ok, {sum(x[1] for x in r)} with the t of the proof, min P(Mgood<=Mbad) = {min(x[0] for x in r):.4f}")
