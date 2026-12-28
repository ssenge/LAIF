# Numerical cross-check of Theorems 1 and 2 (not part of the proof).
# usage: python check.py seed seconds
# Random level weights on small trees. The optimum of mu or lambda_2 is computed with one variable per edge (semidefinite
# program) and compared with the criterion. Every disagreement at solver tolerance is printed and decided with 60 digits.
import sys, time
import numpy as np, cvxpy as cp, mpmath as mp
mp.mp.dps = 60

def flows(Pi):
    Q = [Pi[0]]
    for k in range(1, len(Pi)-1): Q.append(Pi[k]-Q[-1])
    return Q

def level(Pi, Q, sign):
    """sign=+1: walk on levels 1..n killed at level 0; sign=-1: levels 0..n of -P after the sign change"""
    n = len(Q); S = np.zeros((n+1, n+1))
    for k in range(n+1):
        S[k, k] = sign*(Pi[k]-(Q[k-1] if k else 0)-(Q[k] if k < n else 0))/Pi[k]
        if k: S[k, k-1] = S[k-1, k] = Q[k-1]/np.sqrt(Pi[k]*Pi[k-1])
    return S[1:, 1:] if sign > 0 else S

def criterion(Pi):
    """lambda_2, -lambda_N, the numbers w_0..w_{n-1} divided by max d^2"""
    Q = flows(Pi); l, V = np.linalg.eigh(level(Pi, Q, 1)); f = np.abs(V[:, -1])/np.sqrt(Pi[1:])
    d2 = np.diff(np.r_[0, f])**2; w = 0; W = []
    for x in d2[::-1]: w = x-w; W.append(w)
    return l[-1], np.linalg.eigvalsh(level(Pi, Q, -1))[-1], np.array(W[::-1])/d2.max()

def sdp(m, pi, obj):
    par = [-1]; lev = [0]; cur = [0]
    for i, c in enumerate(m):
        new = []
        for v in cur:
            for _ in range(c): par.append(v); lev.append(i+1); new.append(len(par)-1)
        cur = new
    N = len(par); p = pi[lev]; p = p/p.sum(); v = np.sqrt(p); q = cp.Variable(N-1, nonneg=True); s = cp.Variable()
    inc = np.zeros((N, N-1)); C = []
    for x in range(1, N):
        b = np.zeros(N); b[x] = 1/v[x]; b[par[x]] = -1/v[par[x]]; C.append(np.outer(b, b).ravel()); inc[x, x-1] = inc[par[x], x-1] = 1
    A = np.eye(N)-cp.reshape(np.array(C).T@q, (N, N), order="C")
    con = [inc@q <= p, s*np.eye(N)-(A-np.outer(v, v)) >> 0]
    if obj == "mu": con.append(s*np.eye(N)+A >> 0)
    cp.Problem(cp.Minimize(s), con).solve(solver=cp.CLARABEL, max_threads=1)
    return s.value

def top(Pi, Q):
    n = len(Q); S = mp.matrix(n, n)
    for k in range(1, n+1):
        S[k-1, k-1] = (Pi[k]-Q[k-1]-(Q[k] if k < n else 0))/Pi[k]
        if k > 1: S[k-1, k-2] = S[k-2, k-1] = Q[k-1]/mp.sqrt(Pi[k]*Pi[k-1])
    return max(mp.eigsy(S, eigvals_only=True))

def descent(Pi, k):
    """w_k < 0: open the constraint of level k by eps, keep the others tight; the decrease of lambda_2 divided by eps"""
    Pi = [mp.mpf(float(x)) for x in Pi]; Q = flows(Pi); eps = mp.mpf(10)**-15*min(Q); v = []
    for j in range(len(Q)): v.append(-(v[-1] if v else 0)-(j == k))
    R = [a+eps*b for a, b in zip(Q, v)]
    assert min(R) > 0 and R[-1] <= Pi[-1]
    return (top(Pi, Q)-top(Pi, R))/eps

if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); T = time.time(); c = {}; skip = flags = 0
    while time.time()-T < float(sys.argv[2]):
        n = rng.integers(1, 5); m = np.where(rng.random(n) < .6, 1, rng.integers(1, 4, n)); m[0] = rng.integers(2, 4)
        M = np.cumprod(np.r_[1, m])
        if M.sum() > 17: continue
        Q = np.exp(rng.normal(0, .8, n)); Pi = np.r_[Q[0], Q[:-1]+Q[1:], Q[-1]*(1+np.exp(rng.normal(0, 1.5)))]
        obj = "mu" if rng.random() < .6 else "lambda_2"; l, nu, W = criterion(Pi)
        if Pi[1] >= 2*Pi[0] and all(Pi[2:] >= Pi[1:-1]): assert nu <= l+1e-12
        if abs(W.min()) < 1e-3 or abs(l-nu) < 1e-6: skip += 1; continue
        s = sdp(m, Pi/M, obj); val = l if obj == "lambda_2" else max(l, nu); pred = W.min() > 0 and (obj == "lambda_2" or nu < l)
        assert s < val+1e-6
        c[obj, bool(pred)] = c.get((obj, bool(pred)), 0)+1
        if pred != (val-s < 2e-7):
            flags += 1; g = descent(Pi, int(W.argmin())) if not pred and nu < l or obj == "lambda_2" and not pred else None
            print("flag", m.tolist(), Pi.round(4).tolist(), obj, "criterion:", "optimal" if pred else "not optimal", "solver gap %.1e" % (val-s),
                  "| 60 digits: lambda_2 decreases, rate", mp.nstr(g, 5) if g is not None else "NOT DECIDED")
            assert g is not None and g > 0
    print("cases", c, "| close to a tie, skipped", skip, "| flags", flags, "all decided in favour of the criterion")
