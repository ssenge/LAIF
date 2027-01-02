"""Checks for PROOFS.md, Part III: step costs (Lemma 6), exit probability (Lemma 5), Theorem 4 at several scales s, products, and a small ratio search."""
import numpy as np
rng = np.random.default_rng(519)
spec = lambda W: W
# both kernels use only sums and products of nonnegative numbers, so small entries keep their relative accuracy
def heat(W, t):
    r = W.sum(1); m = max(r.max()*t, 1e-12); k = max(0, int(np.ceil(np.log2(m))) + 3); N = W*t/2**k + np.diag((m - r*t)/2**k)
    T = P = np.eye(len(W))
    for j in range(1, 14): T = T@N/j; P = P + T
    P = P*np.exp(-m/2**k)
    for _ in range(k): P = P@P
    return P/P.sum(1, keepdims=True)
def res(W, s):
    r = W.sum(1); m = r.max()*s; K = (W*s + np.diag(m - r*s))/(1 + m); U = np.eye(len(W)) + K
    while K.max() > 1e-250:
        K = K@K; U = U + U@K
        if K.sum(1).max() < 1e-40: break
    return U/(1 + m)
ent = lambda P: -(P*np.log(np.where(P > 0, P, 1))).sum()/len(P)
def dist(U): u = np.diag(U); return -np.log(U/np.sqrt(np.outer(u, u))), u
def rand(n, p, sc):
    W = np.triu((rng.random((n, n)) < p)*np.exp(sc*rng.normal(size=(n, n))), 1)
    for i in range(n-1): W[i, i+1] += .05                       # keep the graph of l' connected
    return W + W.T
def lower(W):
    m = rng.choice([0, 0, 1, .3], size=W.shape); m = np.triu(m, 1); return W*(m + m.T)
def loc(Q):                                                     # h_y and the masks S_y
    n = len(Q); h = np.zeros(n); S = np.zeros((n, n), bool)
    for y in range(n):
        o = np.sort(Q[y])[::-1]; k = np.searchsorted(np.cumsum(o), 15/16 - 1e-13); h[y] = max(0, -np.log(o[k])); S[y] = Q[y] >= o[k]
    return h, S
steps = [0, 0]; worst = 0.
for trial in range(250):
    n = int(rng.integers(3, 26)); W1 = rand(n, rng.choice([.1, .3, 1]), rng.choice([.5, 2])); W0 = lower(W1)
    S1, S0 = spec(W1), spec(W0); P1, P0 = heat(S1, 1), heat(S0, 1); H1, H0 = ent(P1), ent(P0); q = lambda P: 1 - np.trace(P)/n
    assert q(P0) <= 1.3*q(P1) + 1e-9 and q(P1) <= H1 + 1e-9
    for s in (.1, 1, 7):
        Q = heat(S1, s); d, u = dist(res(S1, s)); h, _ = loc(Q); Hs = ent(Q); loce = -(Q*np.log(Q)).sum(1)
        phi = np.sqrt(Q); g = np.sqrt(np.maximum(0, ((phi[:, None]-phi[None])**2).sum(2)))
        lq = np.log(Q); J = ((Q[:, None]-Q[None])*(lq[:, None]-lq[None])).sum(2); off = ~np.eye(n, dtype=bool)
        base = h[:, None] + h[None]/2; one = off & (g <= 1)
        assert (h <= 16*loce + 1e-9).all() and (d[one] <= (base + 4.88)[one] + 1e-7).all() and (d[off] <= (base + 2*J + 3.11)[off] + 1e-7).all()
        steps[0] += one.sum(); steps[1] += (off & ~one).sum()
        DL = (W0*J).sum()/(2*n); D = (W1*J).sum()/(2*n); assert DL <= D + 1e-9 and D <= Hs/s + 1e-7
        Bs = np.log(1/u).mean(); assert Bs <= 1.368*Hs + 1e-9
        EdZ = (P0*d).sum()/n; assert H0 <= Bs + EdZ + 1e-8
        assert EdZ <= (24*loce.max() + 4.88)*(q(P0) + 50*DL) + 4*DL + 1e-8
        if s == 1:
            worst = max(worst, EdZ/(Bs + (P1*d).sum()/n)); assert H0 <= (256 + 1232*loce.max())*H1
print("step pairs checked (type 1, type 2):", steps, " max E d(Z)/(B+E d(X)) at s=1: %.4f" % worst)
# products: additivity of the metric, l not a product
for trial in range(30):
    a, b = rng.integers(3, 7, 2); A, B = rand(a, .5, 1), rand(b, .5, 1); W1 = np.kron(A, np.eye(b)) + np.kron(np.eye(a), B); W0 = lower(W1); n = a*b
    P0, H1 = heat(spec(W0), 1), ent(heat(spec(W1), 1)); UA, UB = res(spec(A), 1), res(spec(B), 1)
    assert ent(P0) <= -(P0*np.log(np.kron(UA, UB))).sum()/n + 1e-8
    k = max((-(Q*np.log(Q)).sum(1)).max() for Q in (heat(spec(A), 1), heat(spec(B), 1)))
    assert abs(H1 - ent(heat(spec(A), 1)) - ent(heat(spec(B), 1))) < 1e-8 and ent(P0) <= (256 + 1232*k)*H1
# hill climb for the two ratios (information only)
def ratios(W1, M):
    S1, S0 = spec(W1), spec(W1*M); P1, P0 = heat(S1, 1), heat(S0, 1); d, u = dist(res(S1, 1)); B = np.log(1/u).mean(); n = len(u)
    return (P0*d).sum()/n/(B + (P1*d).sum()/n), ent(P0)/ent(P1)
for which in (0, 1):
    best = 0
    for start in range(6):
        n = 8; W = rand(n, .6, 1.5); M = np.where(lower(np.ones((n, n))) > .5, 1., 0.); cur = ratios(W, M)[which]
        for it in range(2500):
            W2, M2 = W.copy(), M.copy(); i, j = rng.choice(n, 2, replace=False)
            if rng.random() < .3: M2[i, j] = M2[j, i] = 1 - M2[i, j]
            else: W2[i, j] = W2[j, i] = np.clip(max(W2[i, j], 1e-3)*np.exp(rng.normal()), 1e-4, 300)
            r = ratios(W2, M2)[which]
            if r > cur: W, M, cur = W2, M2, r
        best = max(best, cur)
    print(("E d(Z)/(B+E d(X))", "H(1)/H'(1)")[which], "largest found on 8 points: %.4f" % best)
print("all asserts passed")
