"""kappa(lambda) of Theorem 4: best ratio sum ln f(d_i,d_{i+1}) / sum (d_i-1) over cycles with degrees 2..N (a lower bound for kappa).
Max-plus closure + bisection; the best simple cycles of length <= 4 are found by enumeration for comparison."""
import numpy as np, itertools, sys
N = 40; d = np.arange(2, N+1.)
def cyc(l, k):                                              # is there a cycle with sum(ln f) - k sum(d-1) > 0 ?
    a, b = np.meshgrid(d, d, indexing='ij'); W = np.log((l*a+(1-l)*b)/(l*b+(1-l)*a))-k*(a-1)
    for v in range(len(d)):
        W = np.maximum(W, W[:, v:v+1]+W[v:v+1, :])
        if W.diagonal().max() > 1e-13: return True
    return False
def ratio(l, c): return sum(np.log((l*x+(1-l)*y)/(l*y+(1-l)*x)) for x, y in zip(c, c[1:]+c[:1]))/sum(x-1 for x in c)
for l in (.02, .1, .2113, .3, .45, .55, .9):
    lo, hi = 0., np.log(max(l/(1-l), (1-l)/l))
    for _ in range(26): m = (lo+hi)/2; lo, hi = (m, hi) if cyc(l, m) else (lo, m)
    q = l*(1-l)*abs(1-2*l); assert q/81 <= hi and lo <= min(64/3*q, np.log(max(l/(1-l), (1-l)/l)))
    c = max((c for n in (3, 4) for c in itertools.permutations(range(2, 19 if n == 3 else 13), n)), key=lambda c: ratio(l, c))
    assert ratio(l, c) <= hi*(1+1e-6)
    print('lam %.4f kappa(degrees<=%d) = %.6f, best cycle of length 3 or 4: %s ratio %.6f, kappa/(lam mu|1-2lam|) = %.3f' % (l, N, lo, c, ratio(l, c), lo/q), flush=True)
print('ALL ASSERTS PASSED')
