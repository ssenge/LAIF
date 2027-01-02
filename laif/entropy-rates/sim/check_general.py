"""Numerical checks of the inequalities in PROOFS.md, Part II, on random small weighted graphs."""
import numpy as np
from math import log, sqrt, ceil, e
rng = np.random.default_rng(1)
def gen(W): return np.diag(W.sum(1)) - W
def heat(L, t):
    w, U = np.linalg.eigh(L); return np.clip((U*np.exp(-t*w)) @ U.T, 1e-300, None)
def ent(P): return -(P*np.log(P)).sum()/len(P)
def h(q): q = np.clip(q, 1e-300, 1-1e-16); return -q*np.log(q)-(1-q)*np.log1p(-q)
def sym(A): A = np.triu(A, 1); return A+A.T
def rates(n):
    k = rng.integers(4)
    W = sym(np.exp(rng.normal(0, rng.choice([.5, 2, 4]), (n, n))) * (rng.random((n, n)) < rng.choice([.1, .3, 1])))
    if k == 0: W = sym(np.eye(n, k=1))*np.exp(rng.normal(0, 3))          # path
    if k == 1: W = np.zeros((n, n)); W[0, 1:] = W[1:, 0] = np.exp(rng.normal(0, 2, n-1))  # star
    return W + sym(np.full((n, n), 1e-9))                                # keep connected
TOL = 1e-7; worst = 9.
for it in range(800):
    n = int(rng.integers(3, 16)); W = rates(n); R = rates(n)*np.exp(rng.normal(0, 3))*(rng.random() < .9)
    L, L2 = gen(W), gen(W+R); H, H2 = ent(heat(L, 1)), ent(heat(L2, 1)); worst = min(worst, H2/H)
    assert H2 >= H/5/max(1, ceil(W.sum(1).max()-TOL)) - TOL                                       # short times
    a = W.sum(1); a1 = a/max(1, a.max()); K = np.clip(np.eye(n)-gen(W)/max(1, a.max())/2, 1e-300, None)
    assert ent(heat(L/max(1, a.max()), 1)) <= 4*ent(K)+TOL                                       # upper bound in A
    assert ent(heat(L2/max(1, a.max()), 1)) >= (1-e**-2)*ent(K)-TOL                              # lower bound in A
    assert H2 >= -log(np.trace(heat(L, 2))/n) - TOL                                              # average return
    assert H2 >= H/(1444+235*sqrt(log(n)))                                                       # Theorem 3
    P, Q = heat(L, 1), heat(L2, 1)
    q, q2 = 1-np.diag(P), 1-np.diag(Q); Hx = -(Q*np.log(Q)).sum(1)
    assert (q <= 3.72*q2+TOL).all() and (Hx >= np.maximum(h(q2), q2/2)-TOL).all() and (h(q) <= 10.4*Hx+1e-5).all()  # F5
    lg = np.log(Q); d = (Q*lg).sum(1); J = d[:, None]+d[None]-Q@lg.T-lg@Q.T; J = np.maximum(J, 0)
    DL, D = (W*J).sum()/2/n, ((W+R)*J).sum()/2/n
    eps = 1e-4; fd = (ent(heat(L2, 1+eps))-ent(heat(L2, 1-eps)))/2/eps
    if Q.min() > 1e-9: assert abs(fd-D) < 1e-3*(1+D)                                             # F3
    assert DL <= D+TOL and (Q.min() < 1e-9 or D <= H2+1e-5)                                      # (1)
    phi = np.sqrt(Q); d2 = ((phi[:, None]-phi[None])**2).sum(2); assert (d2 <= J/4+TOL).all()    # 3.1
    hy = np.empty(n)
    for y in range(n):
        s = np.sort(Q[y])[::-1]; i = np.searchsorted(np.cumsum(s), 15/16-1e-12); hy[y] = max(0, -log(s[min(i, n-1)]))
    assert ((d2 <= 1).sum(1) <= 16*np.exp(hy)+TOL).all()                                         # 3.2 (i)
    for j in (.1, 1, 3): assert ((J <= j).sum(1) <= np.exp(hy+2*j+1)+TOL).all()                  # 3.2 (ii)
    c = np.where(d2 <= 1, hy[:, None]+4, np.inf); c = np.minimum(c, np.where(J >= 1, hy[:, None]+2*J+4, np.inf))
    for k in range(n): c = np.minimum(c, c[:, [k]]+c[[k]])
    np.fill_diagonal(c, np.inf); assert (np.exp(-2*c).sum(1) <= 1).all()                         # 3.3
    S = rng.random(n) < .3
    if S.any() and not S.all():                                                                  # F4
        u = lambda M: np.linalg.solve((np.eye(n)+M)[np.ix_(~S, ~S)], -M[np.ix_(~S, S)].sum(1)).sum()
        assert u(L2) >= u(L)-TOL
# 3.5, 3.6 by simulation of the walks on a few graphs
def path(W, x):
    t, out = 0., [x]; a = W.sum(1)
    while True:
        t += rng.exponential(1/a[x])
        if t > 1: return out
        x = int(rng.choice(len(W), p=W[x]/a[x])); out.append(x)
for it in range(12):
    n = 12; W = np.minimum(rates(n), 3); R = np.minimum(rates(n), 3)*(it % 3 > 0)
    Q = heat(gen(W+R), 1); phi = np.sqrt(Q); lg = np.log(Q); d = (Q*lg).sum(1); J = d[:, None]+d[None]-Q@lg.T-lg@Q.T
    DL = (W*J).sum()/2/n; N = []
    for _ in range(200):
        p = path(W, int(rng.integers(n))); a, k = p[0], 0
        for z in p:
            if np.linalg.norm(phi[z]-phi[a]) >= .5: a, k = z, k+1
        N.append(k)
    assert np.mean(N) <= 25*DL + 4*np.std(N)/14 + 1e-3
# constants
assert 1+e < 3.72 and e*e/(e-1)*32 <= 138 and 4*2*25*138 == 27600 and 27600**.5 <= 167 and 55200**.5 <= 235
assert 10.4+(2+2*(log(32)+4))*7.44 <= 137 and 4*(log(32)+4)*25+8 <= 755 and 137+276*2+755 == 1444
assert 16*e**-8+e**-5/(1-e**-2) < .02
print("all checks passed; smallest H'/H seen", worst)
