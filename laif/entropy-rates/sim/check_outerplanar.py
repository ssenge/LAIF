"""Checks of PROOFS.md, Part I: cut decomposition of -log of the resolvent, Theorems 1 and 2, and a search outside the class."""
import numpy as np
from itertools import combinations
from math import e, exp, log
rng = np.random.default_rng(5); K = 1.3; C = 3.6
gen = lambda W: np.diag(W.sum(1)) - W
def heat(W, t=1.):
    w, V = np.linalg.eigh(gen(W)); return (V*np.exp(-t*w)) @ V.T
res = lambda W: np.linalg.inv(np.eye(len(W)) + gen(W))
xl = lambda A, B: -(A*np.log(np.clip(B, 1e-300, None))).sum()/len(A)     # cross entropy
def sym(A): A = np.triu(A, 1); return A + A.T
def outerplanar(n, chords=True):                                          # random weighted outerplanar graph, order 0..n-1
    W = np.zeros((n, n)); s = rng.choice([.5, 1.5, 2.5]); r = lambda: exp(rng.normal(0, s))
    for i in range(n): W[i, (i+1) % n] = W[(i+1) % n, i] = r()
    def rec(a, b):
        if b-a < 2: return
        c = int(rng.integers(a+1, b))
        for p, q in ((a, c), (c, b)):
            if q-p > 1 and rng.random() < .8: W[p, q] = W[q, p] = r()
            rec(p, q)
    if chords: rec(0, n-1)
    return W
def tree(n):
    W = np.zeros((n, n)); s = rng.choice([.5, 2, 3])
    for i in range(1, n): j = int(rng.integers(i)); W[i, j] = W[j, i] = exp(rng.normal(0, s))
    return W
def metric(U): u = np.diag(U); return .5*np.log(np.outer(u, u)) - np.log(U)
def cuts(d):                                                              # Lemma 3: weights alpha_ij, rebuilt metric
    n = len(d); r = np.zeros((n, n)); lo = 0.
    for i, j in combinations(range(n), 2):
        a = .5*(d[i, j]+d[i+1, (j+1) % n]-d[i, (j+1) % n]-d[i+1, j]); lo = min(lo, a)
        s = np.zeros(n); s[i+1:j+1] = 1; r += a*np.abs(s[:, None]-s[None])
    return lo, r
def below(W): return W*sym(rng.random(W.shape)**rng.choice([.3, 1, 5]))*sym((rng.random(W.shape) < rng.choice([.5, .8, 1.])).astype(float))
def pair(Wl, Wp, A=None, single=True):
    P, P1 = heat(Wl), heat(Wp); H, H1 = xl(P, P), xl(P1, P1)
    U, U1 = res(Wl), res(Wp); A = U1 if A is None else A
    assert H <= xl(P, A)+1e-8 and xl(P, A) <= K*xl(P1, A)+1e-8 and xl(P1, A) <= (3+1/e)*H1+1e-8 and H <= C*H1+1e-8
    if single: assert xl(U, U) <= xl(U1, U1)+1e-8
    return H1/H if H > 1e-6 else 9.
if __name__ == "__main__":
    lam = np.logspace(-6, 4, 400001); assert ((1-np.exp(-lam))*(1+lam)/lam).max() <= K and 1+2*K <= C+1e-12
    w = 9.
    for it in range(1500):
        n = int(rng.integers(3, 12)); W = outerplanar(n, it % 3 > 0); d = metric(res(W)); lo, r = cuts(d)
        assert lo > -1e-8 and np.abs(r-d).max() < 1e-7                   # Lemmas 2, 3
        w = min(w, pair(below(W), W)); T = tree(n); w = min(w, pair(below(T), T))
    print("outerplanar and trees: min H'/H at time 1 =", round(w, 4))
    w = 9.
    for it in range(300):                                                 # products, subgraph not a product
        k = int(rng.integers(2, 4)); W = np.zeros((1, 1)); A = np.ones((1, 1))
        for _ in range(k):
            m = int(rng.integers(2, 5)); c = rng.integers(3)
            F = tree(m) if c == 0 or m < 3 else outerplanar(m) if c == 1 else (np.ones((m, m))-np.eye(m))*exp(rng.normal())
            W = np.kron(W, np.eye(m))+np.kron(np.eye(len(W)), F); A = np.kron(A, res(F))
        w = min(w, pair(below(W), W, A, False))
    print("products: min H'/H at time 1 =", round(w, 4))
    bad, w, wt = 0, 9., 9.                                                # all graphs: no claim, search only
    for it in range(6000):
        n = int(rng.integers(4, 13)); W = sym(np.exp(rng.normal(0, rng.choice([1, 3]), (n, n)))*(rng.random((n, n)) < rng.choice([.3, .6])))
        V = below(W); U, U1 = res(V), res(W); a, b = xl(U, U), xl(U1, U1)
        if a > 1e-4: w = min(w, b/a); bad += b < a*(1-1e-9)
        P, P1 = heat(V), heat(W); a, b = xl(P, P), xl(P1, P1)
        if a > 1e-4: wt = min(wt, b/a)
    print("general graphs: exponential time violations", bad, "min ratio", round(w, 5), "| time 1 min ratio", round(wt, 5))
    print("all asserts passed")
