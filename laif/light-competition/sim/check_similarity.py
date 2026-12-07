"""Checks for Theorem 4 (lognormal growth factor). (a) closed form of s_xx + s_yy at a monomorphic singular strategy
against finite differences of the model; (b) G(v0) = 2 L B - A^2 + rho A - L^2 > 0 on a grid; (c) convexity of the
normal hazard on [-1, 0] by a monotone certificate (Sampford's bound covers v >= 0, and v <= -1 is trivial)."""
import mpmath as mp
mp.mp.dps = 60
rho = lambda v: mp.npdf(v)/mp.ncdf(-v); L = lambda v: -mp.log(mp.ncdf(-v))
def mus(v0): return [mp.quad(lambda v: v**k*rho(v), [-mp.inf, v0]) for k in range(3)]
def sum2(Mp, tau):            # s_xx + s_yy = (2/tau^2) (P_zz - P_z P_zM / P_M) / P at zeta = 0
    v0 = -mp.ndtri(1/Mp) if hasattr(mp, 'ndtri') else mp.findroot(lambda v: mp.ncdf(-v) - 1/Mp, 0)
    m0, m1, m2 = mus(v0); ph, Pb = mp.npdf(v0), 1/Mp
    P, Pz, Pzz = m0*Pb + mp.ncdf(-v0), m1*Pb + ph, (m2 - m0)*Pb + v0*ph
    PM, PzM = -m0*Pb**2, -m1*Pb**2
    return 2/tau**2*(Pzz - Pz*PzM/PM)/P
# (a) values from sim/pair.py (finite differences of the full model): (sigma, M', s_xx + s_yy)
for sig, Mp, fd in [(0.4, 3.589548, 1.479025), (0.8, 12.231954, 0.865722), (0.2, 2.060865, 2.633727), (0.1, 1.548398, 4.809646)]:
    cf = sum2(mp.mpf(Mp), mp.mpf(sig))
    print(f"(a) sigma={sig}: closed form {mp.nstr(cf, 5)}, finite differences {fd}")
    assert abs(cf - fd) < 2e-3*fd
# (b)
for v0 in [-8, -5, -3, -2, -1, -0.5, 0, 0.5, 1, 2, 3, 5, 10, 30, 100]:
    A = mp.quad(L, [-mp.inf, v0]); B = mp.quad(lambda v: (v0 - v)*L(v), [-mp.inf, v0]); L0 = L(v0)
    G = 2*L0*B - A**2 + rho(v0)*A - L0**2
    assert G > 0, v0
print("(b) G > 0 on all grid points")
# (c) rho'' > 0 iff rho > (3v + sqrt(v^2 + 8))/4; rho increasing and the bound increasing in v, so on [a, b]
# it suffices that rho(a) > (3b + sqrt(b^2 + 8))/4
a = mp.mpf(-1); n = 0
while a < 0:
    b = min(a + mp.mpf(1)/100, mp.mpf(0)); assert rho(a) - (3*b + mp.sqrt(b**2 + 8))/4 > mp.mpf(10)**-6; a = b; n += 1
print(f"(c) convexity certificate on [-1, 0] with {n} intervals")
print("all checks passed")
