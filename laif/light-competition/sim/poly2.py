"""Exact form of s_xx + s_yy at a singular point of species k in a polymorphic community (any law of omega given by
q and G): s_xx + s_yy = -2 d/dy r_E[E'] = (2/J(x)) int q'(s - x) phi'(B(s)) B'(s) ds, where
B' = m_k q(. - x) + sum_i m_i' G(. - x_i) and the m_i' solve l_B(x_j)[B'] = 0 for all j (equilibrium kept)."""
import numpy as np, sys
from scipy.special import erfc
gam, dl, T = 2.0, 1.0, 1.0
def law(sig):
    tau = dl*sig; cq = np.exp(gam**2*sig**2/2); mu = gam*dl*sig**2
    G = lambda x: cq*0.5*erfc((x - mu)/(tau*np.sqrt(2)))
    q = lambda x: cq*np.exp(-(x - mu)**2/(2*tau**2))/np.sqrt(2*np.pi*tau**2)
    dq = lambda x: -(x - mu)/tau**2*q(x)
    return tau, G, q, dq
def total(sig, X, m, k, npts=400001, full=False):
    tau, G, q, dq = law(sig)
    s = np.linspace(X.min() - 12*tau - 1, X.max() + 12*tau + 1, npts); h = s[1] - s[0]
    B = sum(mj*G(s - xj) for xj, mj in zip(X, m)); phi = np.minimum(1/B, T**gam)
    dphi = np.where(1/B < T**gam, -1/B**2, 0.0)
    J = lambda y: np.sum(q(s - y)*phi)*h
    lB = lambda y, f: np.sum(q(s - y)*dphi*f)*h/J(y)
    x = X[k]; n = len(X)
    A = np.array([[lB(X[j], G(s - X[i])) for i in range(n)] for j in range(n)])
    b = np.array([lB(X[j], m[k]*q(s - x)) for j in range(n)])
    mp = np.linalg.solve(A, -b)
    Bp = m[k]*q(s - x) + sum(mp[i]*G(s - X[i]) for i in range(n))
    val = 2*np.sum(dq(s - x)*dphi*Bp)*h/J(x)
    return (val, mp, np.linalg.cond(A)) if full else val
if __name__ == "__main__":
    # against finite differences of the full model (sim/pair.py at sigma = 0.4, F = 4; sim/poly.py for four species)
    a = total(0.4, np.array([1.251578]), np.array([2.6065]), 0)
    b = total(0.3, np.array([-0.54, 0.87, 1.11, 1.46]), np.array([1.87, 2.03, 1.8, 0.87]), 1)
    print(f"one species {a:.4f} (finite differences 1.4790), four species {b:.4f} (finite differences 0.0502)")
    assert abs(a - 1.4790) < 2e-3 and abs(b - 0.0502) < 1e-3
    rng = np.random.default_rng(5); vals = []; ranks = []
    for t in range(400):
        sig = rng.choice([0.1, 0.2, 0.4, 0.8]); n = rng.integers(2, 7); X = np.sort(rng.uniform(-2, 2, n))
        if n > 1 and np.min(np.diff(X)) < 0.1: continue
        m = np.exp(rng.uniform(np.log(0.2), np.log(6), n)); k = rng.integers(n)
        try: v, mp, cond = total(sig, X, m, k, 100001, full=True)
        except np.linalg.LinAlgError: continue
        vals.append(v)
        if cond < 1e6 and abs(mp.sum()) > 1e-8:     # Theorem 5: B' starts with sign (-1)^j, j = height rank of k from below
            ranks.append(np.sign(mp.sum()) == (-1)**(k + 1))
    print(f"{len(vals)} random communities, smallest value {min(vals):.3g}")
    print(f"first sign of B' equals (-1)^j in {sum(ranks)} of {len(ranks)} well-conditioned communities")
    assert min(vals) >= 0 and all(ranks)
