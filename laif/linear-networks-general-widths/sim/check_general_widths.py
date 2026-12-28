"""Checks identities of the general-width proof on random instances."""
import numpy as np
rng = np.random.default_rng(1)
R = lambda *s: rng.standard_normal(s)
def prod(Ws, n):
    P = np.eye(n)
    for W in Ws: P = W @ P
    return P
def loss(Ws, X, Y): return .5*np.sum((prod(Ws, X.shape[0])@X - Y)**2)

# 1. data reduction with rank-deficient X, rank equality
for _ in range(200):
    d0, dN, m0 = rng.integers(1, 6, 3); d = rng.integers(1, min(d0, m0)+1)
    h = list(rng.integers(1, 5, 3)); w = [d0, *h, dN]
    X = R(d0, d)@R(d, m0); Y = R(dN, m0)
    if rng.random() < .5: Y = R(dN, 1)@R(1, m0)
    Ws = [R(w[i+1], w[i]) for i in range(4)]
    U = np.linalg.svd(X)[0][:, :d]; Z = U.T@X; S = Z@Z.T
    ev, V = np.linalg.eigh(S); Sh = V@np.diag(ev**.5)@V.T; Q = Z.T@np.linalg.inv(Sh); M = Y@Q
    F = prod(Ws, d0)@U@Sh
    a = .5*(np.sum(Y**2)-np.sum(M**2)) + .5*np.sum((F-M)**2)
    b = loss(Ws, X, Y); assert abs(a-b) < 1e-8*(1+b)
    assert np.linalg.matrix_rank(M, 1e-8) == np.linalg.matrix_rank(Y@X.T, 1e-8)

# 2. chart identity: Schur complement of the product is the product of the X_i; loss formula
schur = lambda B, r: B[r:, r:] - B[r:, :r]@np.linalg.solve(B[:r, :r], B[:r, r:])
for _ in range(200):
    N = rng.integers(3, 7); r = rng.integers(1, 3); b = rng.integers(1, 4, N+1)
    C = []
    for i in range(N):
        A = .15*R(r+b[i+1], r+b[i]); A[:r, :r] += np.eye(r); C.append(A)
    Xs = []; P = np.eye(r+b[0])
    for i, A in enumerate(C):
        g = P[r:, :r]@np.linalg.inv(P[:r, :r]); be = np.linalg.solve(A[:r, :r], A[:r, r:])
        Xs.append(schur(A, r)@np.linalg.inv(np.eye(b[i])+g@be)); P = A@P
    Psi = prod(Xs, b[0]); assert np.allclose(Psi, schur(P, r), atol=1e-9)
    L = np.diag(1+rng.random(r)); T = R(b[-1], b[0])
    M = np.block([[L, np.zeros((r, b[0]))], [np.zeros((b[-1], r)), T]])
    u11, u12, u21 = P[:r, :r]-L, P[:r, r:], P[r:, :r]
    rhs = .5*sum(np.sum(x**2) for x in (u11, u12, u21)) + .5*np.sum((Psi+u21@np.linalg.solve(L+u11, u12)-T)**2)
    assert abs(rhs-.5*np.sum((P-M)**2)) < 1e-9*(1+rhs)

# residual loss, gradient and Hessian in exact multilinear form
def T0(b, m, D): 
    T = np.zeros((b[-1], b[0])); T[:m, :m] = np.diag(D); return T
def dP(Xs, i, B, n): return prod(Xs[:i]+[B]+Xs[i+1:], n)
def grads(Xs, T):
    n = Xs[0].shape[1]; E = prod(Xs, n)-T; G = []
    for i in range(len(Xs)):
        Rt = prod(Xs[:i], n); Lt = prod(Xs[i+1:], Xs[i].shape[0]); G.append(Lt.T@E@Rt.T)
    return G
def hess(Xs, T):
    n = Xs[0].shape[1]; E = prod(Xs, n)-T
    sl = [(i, a) for i, X in enumerate(Xs) for a in range(X.size)]
    def e(i, a): B = np.zeros(Xs[i].size); B[a] = 1; return B.reshape(Xs[i].shape)
    J = np.array([dP(Xs, i, e(i, a), n).ravel() for i, a in sl]); H = J@J.T
    for p, (i, a) in enumerate(sl):
        for q, (j, c) in enumerate(sl):
            if i < j:
                Y = list(Xs); Y[i] = e(i, a); Y[j] = e(j, c)
                v = np.sum(E*prod(Y, n)); H[p, q] += v; H[q, p] += v
    return H, J

# 3. product identity K prod(grad_i^T) = (K Z)^n, trace = <E,Psi>
c4 = c5 = 0
for _ in range(300):
    N = rng.integers(3, 7); b = rng.integers(1, 4, N+1); m = rng.integers(1, min(b[0], b[-1])+1)
    T = T0(b, m, 1+rng.random(m)); Xs = [R(b[i+1], b[i]) for i in range(N)]
    G = grads(Xs, T); K = prod(Xs[1:-1], b[1]); E = prod(Xs, b[0])-T; Z = Xs[0]@E.T@Xs[-1]
    A = K
    for i in range(1, N-1): A = A@G[i].T
    B = np.linalg.matrix_power(K@Z, N-2)
    assert np.allclose(A, B, atol=1e-8*(1+abs(B).max())); assert abs(np.trace(K@Z)-np.sum(E*prod(Xs, b[0]))) < 1e-8*(1+abs(E).max()**2*50)

# 4. constants in (4) and (5) near singular tuples stay bounded as the scale shrinks
for t in (1e-1, 1e-2, 1e-3):
    c4 = c5 = 0
    for _ in range(60):
        b = [3, 2, 2, 2, 2, 3]; m = 1; T = T0(b, m, [1.3]); N = 5
        # base point: K=0 with random singular patterns, plus size t noise
        base = [R(b[i+1], b[i])*(rng.random() < .6) for i in range(N)]
        z = rng.integers(1, N-1); base[z] *= 0
        if rng.random() < .7: base[0][:, 0] = 0; base[-1][0] = 0
        Xs = [x+t*R(*x.shape) for x in base]
        H, _ = hess(Xs, T); nu = max(0, -np.linalg.eigvalsh(H)[0]); K = prod(Xs[1:-1], 2)
        if nu > .05: continue
        c4 = max(c4, np.linalg.norm(K)/nu)
        for i in range(1, N-1):
            Li = prod(Xs[i+1:-1], b[i+1]); Ri = prod(Xs[1:i], b[1])
            for _s in range(5):
                B = R(b[i+1], b[i]); B /= np.linalg.norm(B); KB = Li@B@Ri
                l = np.linalg.norm(KB@Xs[0][:, :m])+np.linalg.norm(Xs[-1][:m]@KB)
                c5 = max(c5, l/(nu**.5*(nu**.5+np.linalg.norm(KB))+1e-300))
    print("scale", t, "constant in (4):", round(c4, 2), " in (5):", round(c5, 2))
    assert c4 < 20 and c5 < 40

# 5. Lemma 1: at K=0, JK_i=0, K_iA=0 the Hessian form is |H dK P|^2 and is PSD
for _ in range(100):
    b = [2, 2, 2, 2, 3]; m = 1; T = T0(b, m, [1.1])
    X1 = R(2, 2); X1[:, 0] = 0; X4 = R(3, 2); X4[0] = 0
    v = R(2, 1); X2 = R(2, 1)@v.T; q = np.array([[-X2[1, 0]], [X2[0, 0]]]); X3 = R(2, 1)@q.T
    Xs = [X1, X2, X3, X4]; H, J = hess(Xs, T)
    assert np.allclose(X3@X2, 0, atol=1e-9)
    assert all(np.allclose(g, 0, atol=1e-9) for g in grads(Xs, T))
    assert np.linalg.eigvalsh(H)[0] > -1e-9
    rows = np.zeros_like(J); k = X1.size
    for i in (1, 2):
        for ix in np.ndindex(Xs[i].shape):
            V = np.zeros_like(Xs[i]); V[ix] = 1
            dK = X3@V if i == 1 else V@X2
            rows[k].reshape(T.shape)[1:, 1:] = X4[1:]@dK@X1[:, 1:]; k += 1
    assert np.allclose(H, rows@rows.T, atol=1e-9)
print("all checks passed")
