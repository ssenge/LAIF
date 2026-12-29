"""Interval certificate for Theorem 6 of PROOF.md: maximum over ALL times of the QFI, correlated state against product.
State: g*(GHZ-type diagonal) + (1-g)*(product), coherence w*sqrt(p0 p1) between 0..0 and 1..1; p1 = excited population.
Every number is an interval with outward rounding (mpmath.iv). x = lambda*t."""
from math import comb
from mpmath import iv, mp
iv.dps = 25; mp.dps = 40
Q = lambda a, b=1: iv.mpf(a)/iv.mpf(b)

def single(lam, s, e, xe, a):
    """excitation probability and its n-derivative; e = eta, xe = x*eta, a = initial excited population"""
    return s*(1-e) + e*a, (1-e)/lam**2 - 2*xe/lam*(a-s)

def qfi(N, lam, s, p1, w, g, e, xe, cx, cxx):
    """cx, cxx: enclosures of x*eta^N and x^2*eta^N"""
    comps = [(g*(1-p1), Q(0)), (g*p1, Q(1)), (1-g, p1)]
    P, D = [], []
    for k in range(N+1):
        v = d = Q(0)
        for c, a in comps:
            m, dm = single(lam, s, e, xe, a); u = 1-m
            v += c*m**k*u**(N-k)
            if k: d += c*k*m**(k-1)*u**(N-k)*dm
            if k < N: d -= c*(N-k)*m**k*u**(N-k-1)*dm
        P.append(v); D.append(d)
    F = sum((comb(N, k)*D[k]**2/P[k] for k in range(1, N)), Q(0))
    a, b, da, db = P[0], P[N], D[0], D[N]
    z = w**2*p1*(1-p1); r = -Q(N)/lam              # coherence c: c^2 = z e^N, c' = r x c
    c2, c2r, c2rr = z*e**N, z*r*cx, z*r*r*cxx
    A = b*da - c2r; E = a*db - c2r
    BC = a*b*c2rr - c2r*(b*da + a*db) + c2*da*db   # c^2 (b r x - db)(a r x - da)
    return F + (da**2 + db**2 + 2*c2rr + (A**2 + E**2 + 2*BC)/(a*b - c2))/(a+b)

def certify(name, N, n, p1, w, g, x0, share):
    n, p1, w, g = (Q(*z) for z in (n, p1, w, g))
    lam = 2*n+1; s = n/lam; J = 4/(lam**2*(lam**2-1))
    x = Q(*x0); e = iv.exp(-x); m, dm = single(lam, s, e, x*e, p1)
    G = N*dm**2/(m*(1-m))                             # product state at one time: lower bound for its maximum
    target = (G*Q(*share)).a                          # to show: F <= share * G for all times
    # (i) small times: F <= N (J + 4 x/lam^2) by the Kraus bound
    x1 = iv.mpf(mp.floor(1000*mp.mpf((lam**2*(iv.mpf(target)/N - J)/4).a)*0.99)/1000)
    assert (N*(J + 4*x1/lam**2)).b < target and x1.a > 0
    # (iii) large times x >= X >= 2: x e, x e^N, x^2 e^N decrease
    X = Q(8); h = iv.exp(-X); I = lambda z: iv.mpf([0, z.b])
    tail = qfi(N, lam, s, p1, w, g, I(h), I(X*h), I(X*h**N), I(X*X*h**N))
    assert tail.b < target
    # (ii) middle: adaptive bisection
    stack = [(mp.mpf(x1.a), mp.mpf(X.b))]; best = max((N*(J + 4*x1/lam**2)).b, tail.b); cells = 0
    while stack:
        l, u = stack.pop(); x = iv.mpf([l, u]); e = iv.exp(-x); ok = False
        try:
            v = qfi(N, lam, s, p1, w, g, e, x*e, x*e**N, x*x*e**N); up = mp.mpf(v.b)
            ok = mp.isfinite(up) and up < mp.mpf(target)
        except ZeroDivisionError: pass
        if ok: best = max(best, up); cells += 1
        else:
            assert u-l > mp.mpf(10)**-7, (name, l, target)
            c = (l+u)/2; stack += [(l, c), (c, u)]
    print(f"{name}: max F <= {mp.nstr(mp.mpf(best), 7)} < {mp.nstr(mp.mpf(target), 7)} = {share[0]}/{share[1]} x lower bound of max F_prod  ({cells} cells)", flush=True)
CASES = [("pure entangled, N=5, mixing 1, p1=1/50, n=3/2", 5, (3, 2), (1, 50), (1,), (1,), (27, 25), (249, 250)),
         ("thermal mixture, N=5, mixing 1/4, p1=1/20, n=3/2", 5, (3, 2), (1, 20), (1, 4), (1, 4), (23, 20), (99, 100)),
         ("E: thermal mixture, N=5, mixing 3/4, p1=1/25, n=3/2", 5, (3, 2), (1, 25), (3, 4), (3, 4), (9, 8), (499, 500)),
         ("B: two qubits, entangled, p1=1/50, n=1", 2, (1,), (1, 50), (1, 10), (1,), (6, 5), (199, 200))]
if __name__ == "__main__":
    for c in CASES: certify(*c)
