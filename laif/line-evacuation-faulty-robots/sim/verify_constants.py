"""Exact rational proof of (S) and (P) in PROOF.md, Sections 6 and 7.  Usage: python3 verify_constants.py
Psi increases with u, so  zeta*Psi(1-zeta) <= z1*Psi(1-z0) on [z0,z1]  and  p(q)*Psi(1-1/q) <= max p * Psi(1-1/q1) on [q0,q1].
Independent grid check; the proofs in PROOF.md do not depend on it."""
from fractions import Fraction as F
import math
def Psi(u, m0, nu, m1=None):
    """upper bound of Psi(u) for all mu in [m0,m1] (m1 = m0: exact); None if H(u) < 1 for all these mu"""
    m1 = m1 or m0
    H0, H1, A0, A1 = m0*(m0*u-1), m1*(m1*u-1), (m0-1)*u, (m1-1)*u
    if H1 < 1: return None
    H0 = max(H0, 0)
    if (m1*m1-m1-1)*u < m1 or m1*m1-2*m1-1 <= 0: G = min((max(1, A1)+H1)/2, m1*u)
    else: G = m1*u
    d1 = 1+(2*G-1)/m1                                   # 1-a+2aG, decreasing in mu
    if m1 == m0: d2 = max(F(1), 2*G-A0)
    else: d2 = max(F(1), H0+max(1-A1, F(0)))            # 2 Gamma - A = H + max(1-A, 0)
    inv = max(1/d1, 1/d2)
    if m1 > 2: inv = max(inv, (m1-2)/(m1-1))
    return G**nu*inv
def S(m0, nu, N, m1=None):
    best = (F(0), None)
    for k in range(N):
        P = Psi(1-F(k, N), m0, nu, m1)
        if P is None: break                             # H(1-zeta) < 1 from here on
        best = max(best, (F(k+1, N)*P, F(k, N)))
    return best
def Pq(m, nu, N):
    best, split = (F(0), None), (F(0), None); p = lambda q: (1-q/m)*q**(nu-1); top = F(nu-1, nu)*m
    for k in range(N):
        q0, q1 = 1+(m-1)*F(k, N), 1+(m-1)*F(k+1, N); P = Psi(1-1/q1, m, nu)
        if P is None: continue
        v = (p(top) if q0 <= top <= q1 else max(p(q0), p(q1)))*P
        best = max(best, (v, q0))
        if q1*(m-2) > m-1: split = max(split, (v, q0))  # part A > 1
    return best, split
def fl(x, n=9): return math.ceil(x*10**n)/10**n         # rounded up
if __name__ == '__main__':
    m = F(27064, 10000)
    s = S(m, 3, 20000); p, p1 = Pq(m, 3, 60000)
    print('nu 3 mu', float(m), 'lambda', float(1+2*m), '(S) <', fl(s[0]), 'zeta', float(s[1]), ' (P) <', fl(p[0]), 'q', float(p[1]), ' part A>1 <', fl(p1[0])); assert s[0] < 1 and p[0] < 1
    s = S(F(24142, 10000), 4, 20000, F(24143, 10000)); print('nu 4 mu in [2.4142,2.4143] F <', fl(s[0])); assert s[0] < 1 and F(24142, 10000)**2-2*F(24142, 10000)-1 < 0 < F(24143, 10000)**2-2*F(24143, 10000)-1
    for nu in (5, 6, 7, 8, 9, 11, 21, 51):
        lo, hi = 16181, 24142
        while hi-lo > 1:                                # coarse search, then the exact proof with a fine grid
            c = (lo+hi)//2; lo, hi = (c, hi) if S(F(c, 10000), nu, 1000)[0] < 1 else (lo, c)
        while S(F(lo+1, 10000), nu, 20000)[0] < 1: lo += 1
        m = F(lo, 10000); s = S(m, nu, 20000); assert s[0] < 1 and m*m-2*m-1 < 0
        print('nu', nu, 'mu', float(m), 'lambda >', float(1+2*m), 'F <', fl(s[0]), 'zeta', float(s[1]), flush=True)
    s = S(F(23116, 10000), 5, 80000); assert s[0] < 1   # table row nu = 5: the margin needs the finer grid
    print('nu 5 mu 2.3116 lambda > 5.6232 F <', fl(s[0]), 'zeta', float(s[1]))
    print('ALL CONSTANTS OK')
