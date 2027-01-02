"""Checks for TRANSITIVE.md: the constant of Theorem 3, the root a*, and the bounds on Cayley graphs."""
from math import tanh
import numpy as np
N=2_000_000; t=(np.arange(N)+.5)*np.pi/N; J=14; W=sum(4.**-j*np.cos(2**j*t) for j in range(J)); err=2*np.pi/(2*N)+4.**-J*4/3
C = 1 - .75*(W.min()-err); print('min W', W.min(), 'constant', C); assert C < 1.588 and 1/(2*1.588) > .3148
a = 1.68789; assert a - tanh(a/2) < 1 < a + 1e-5 - tanh((a+1e-5)/2); assert 1/(2*(a+1e-5)) > .2962
def ratio(W):
    n = len(W); K = np.linalg.pinv(np.diag(W.sum(1)) - W); R = 2*(K[0, 0] - K[0]); return R.max(), R.mean()
rng = np.random.default_rng(1); worst = 0; cnt = 0
for _ in range(1500):                          # weighted Cayley graphs of odd abelian groups
    dims = [(3,), (5,), (9,), (15,), (21,), (33,), (3, 3), (3, 5), (3, 3, 3), (3, 9), (5, 5)][rng.integers(11)]
    E = np.array(np.unravel_index(np.arange(np.prod(dims)), dims)).T; n = len(E); w = np.exp(rng.normal(0, rng.choice([0, 1, 4]), n))*(rng.random(n) < rng.choice([.2, .5, 1])); w[0] = 0
    D = np.ravel_multi_index(tuple(((E[:, None] - E[None]) % dims).transpose(2, 0, 1)), dims); A = w[D] + w[D].T
    if np.linalg.eigvalsh(np.diag(A.sum(1)) - A)[1] < 1e-6: continue
    M, m = ratio(A); worst = max(worst, M/m); cnt += 1; assert M <= 1.588*m + 1e-9
print('odd abelian:', cnt, 'graphs, largest Rmax/Rbar', worst)
for _ in range(1500):                          # circulants with unit conductances
    n = int(rng.integers(3, 40)); s = {int(g) for g in rng.integers(1, n, rng.integers(1, 6))}; A = np.zeros((n, n))
    for g in s:
        for x in range(n): A[x, (x+g) % n] = A[(x+g) % n, x] = 1
    if np.linalg.eigvalsh(np.diag(A.sum(1)) - A)[1] < 1e-9: continue
    d = A[0].sum(); M, m = ratio(A); assert m >= M/2 + (1-2/n)**2/(d+1) - 1e-9 and M >= 2/(d+1) - 1e-9 and M <= 1.5*m*n*n/(n*n-1) + 1e-9
print('all ok')
