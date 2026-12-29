"""d=3, beta_min: birth-death chain of the first row alone, its rates averaged over the conditional stationary law of rows 2 and 3
(cut at 9 sqrt(n)); lowest eigenvalue when the chain is stopped at the ends of a window around the degenerate point. Compared with
the limit of Theorem 1. This exit rate bounds (1 - weight of the window)*gap from above; for n of order 1000 the window carries about 99 per cent
of the weight, so the values may lie below the gap printed by chain.py. Floating point, not part of the proof."""
import numpy as np, math, sys
from scipy.special import gammaln
from scipy.linalg import eigh_tridiagonal
from chain import consts, e0
c = consts(3)
def run(n, t=0., K=9.):
    b = c['b']+t*n**(-2/3); w = K*n**(-1/3); lo = int(n*max(.42, c['x']-w)); hi = int(n*min(.85, c['x']+w))
    k = np.arange(lo, hi+1); u = np.empty(len(k)); v = u.copy(); lm = u.copy()
    for a, kk in enumerate(k):
        s = n-kk; g = np.arange(s % 2, int(9*math.sqrt(n)), 2); l2 = (s+g)//2; l3 = s-l2
        ok = (l2 <= kk-1) & (l3 >= 1); g, l2, l3 = g[ok], l2[ok], l3[ok]
        A, B, C = kk+2., l2+1., l3+0.
        lp = 2*np.log((A-B)*(A-C)*(B-C))-gammaln(B+1)-gammaln(C+1)+b/n*((kk**2+l2.astype(float)**2+l3.astype(float)**2)/2-.5*kk-1.5*l2-2.5*l3)
        m = lp.max(); p = np.exp(lp-m); Z = p.sum(); lm[a] = m+math.log(Z)-math.lgamma(A+1); p /= Z
        r = n-(A)*(1-1/(A-B))*(1-1/(A-C))                               # n*(1-p_1)
        # up: remove from row 2 or 3, add to row 1 (weight 1)
        p2 = B*(1-1/(B-A))*(1-1/(B-C)); p3 = C*(1-1/(C-A))*(1-1/(C-B))
        q12 = (1+1/(A-B+1))*(1+1/(A-C))/3; q13 = (1+1/(A-B))*(1+1/(A-C+1))/3
        u[a] = (p*(p2*q12+p3*q13)).sum()
        q2 = (1+1/(B-A+1))*(1+1/(B-C))/3; q3 = (1+1/(C-A+1))*(1+1/(C-B))/3
        v[a] = (p*(n-r)*(q2*np.exp(-b*(A-B-1)/n)+q3*np.exp(-b*(A-C-1)/n))).sum()
    if n <= 1000: assert abs(np.exp(np.diff(lm))*v[1:]/u[:-1]-1).max() < 1e-6   # detailed balance of the averaged chain
    return eigh_tridiagonal(u+v, -np.sqrt(u[:-1]*v[1:]), select='i', select_range=(0,0))[0][0]*n**(1/3)
if __name__ == "__main__":
    for t in (-2., 0., 2.):
        lim = c['scale']*e0(c['mu']*t); v = [run(n, t) for n in (10**3, 10**4, 10**5)]
        print("tau", t, "limit", round(lim, 5), "n^(1/3)*eigenvalue at n=10^3,10^4,10^5:", np.round(v, 5), flush=True)
        assert v[0] < v[1] < v[2] < lim
