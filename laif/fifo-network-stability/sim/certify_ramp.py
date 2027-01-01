"""Single-diverge network of certify1.py with an entry link of unlimited storage (s_e = infinity, inflow always d = 1).
While phi_e(x_e) > s_a(0)/beta_a >= m_u(x), the links a, b1, b2, c form a closed system: F_a, F_b1, F_b2, F_c do not
depend on x_e.  The tubes of certify1.py (there x_e > 8, so phi_e is never the minimum) are therefore tubes of this
system as well.  Along them y_u <= min(s_a(lo_a)/beta_a, s_b1(lo_b1)/beta_b1), which is integrated here with outward
rounding.  gain = T1 - int_0^T2 y_u bounds x_e(tau) - x_e(0) from below, drop = max_t (int_0^t y_u - t).
Run: python certify_ramp.py [from] [to]   (rows of sub-boxes, default 0 24; prints PASS and the two bounds)"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from numba import njit
import certify1 as c
from certify1 import dn, up, n, SEC, TH, A_, B1, B2, E_, OTH, segment, sup, phi, mul, inv, mn, BETA_A, BETA_B1, XE_LO, XE_UP

@njit(cache=False)
def tube(LO, HI, tol, hmax, hwin, zone):
    lo, hi, h, steps = LO.copy(), HI.copy(), 1e-3, 0
    tl, tu, acc, drop = 0.0, 0.0, 0.0, 0.0                       # time from below / above, integral of y_u from above
    armed, T1 = False, 0.0
    wl = np.full(n, np.inf); wh = np.full(n, -np.inf); mine = np.inf; dist = np.inf
    while True:
        if hi[SEC] < TH: armed, T1 = True, tl; wl[:] = np.inf; wh[:] = -np.inf
        if armed and lo[SEC] > TH: break
        h, lo, hi, hl, hh, rate = segment(lo, hi, min(h, hwin if armed and TH - hi[SEC] < zone else hmax), tol)
        y = mn(mul(sup(A_, (hl[A_], hl[A_], 0.0, 0.0)), inv(BETA_A)), mul(sup(B1, (hl[B1], hl[B1], 0.0, 0.0)), inv(BETA_B1)))[1]
        acc = up(acc + up(h * y)); drop = max(drop, up(acc - tl))   # covers every time of the segment (int up to its end, t >= its start)
        tl = dn(tl + h); tu = up(tu + h); steps += 1
        mine = min(mine, hl[E_]); d = -np.inf
        for i in range(n):
            d = max(d, hl[i] - XE_UP[i], XE_LO[i] - hh[i])
            if armed: wl[i] = min(wl[i], hl[i]); wh[i] = max(wh[i], hh[i])
        dist = min(dist, d)
        h *= min(1.5, 0.9 * (tol / rate) ** 0.5) if rate > 0 else 1.5
    return wl, wh, T1, tu, dn(T1 - acc), drop, mine, steps, dist

if __name__ == "__main__":
    t0 = time.time(); k0, k1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, c.MA)
    one = lambda x: (x, x, 0.0, 0.0)
    mmax = mul(sup(A_, one(0.0)), inv(BETA_A))[1]                 # m_u <= s_a(0)/beta_a everywhere
    assert phi(E_, one(0.53))[0] > mmax and phi(E_, one(8.0))[0] > mmax
    LO, HI = np.array(c.LO0), np.array(c.HI0)
    ea = [c.LO0[A_] + (c.HI0[A_] - c.LO0[A_]) * k / c.MA for k in range(c.MA)] + [c.HI0[A_]]
    eb = [c.LO0[B2] + (c.HI0[B2] - c.LO0[B2]) * k / c.MB for k in range(c.MB)] + [c.HI0[B2]]
    G, D, M, Ta, Tb, S, W = np.inf, 0.0, np.inf, np.inf, 0.0, 0, np.inf
    for ka in range(k0, k1):
        for kb in range(c.MB):
            lo, hi = LO.copy(), HI.copy(); lo[A_], hi[A_], lo[B2], hi[B2] = ea[ka], ea[ka + 1], eb[kb], eb[kb + 1]
            wl, wh, T1, T2, gain, drop, mine, st, d = tube(lo, hi, c.TOL, c.HMAX, c.HWIN, c.ZONE)
            assert mine > 8.0 and gain > 0                        # x_e > 8 on the tube: y_u = m_u there
            for j in OTH: assert c.LO0[j] <= wl[j] and wh[j] <= c.HI0[j]
            G, D, M, Ta, Tb, S, W = min(G, gain), max(D, drop), min(M, mine), min(Ta, T1), max(Tb, T2), S + st, min(W, d)
    print(f"rows {k0}..{k1}: gain per return >= {G:.6f}, drop <= {D:.6f}, x_e >= {M:.4f} on the tubes, "
          f"return times in [{Ta:.6f}, {Tb:.6f}], {S} segments, dist {W:.5f}, m_u <= {mmax:.5f}  PASS ({time.time()-t0:.0f} s)")
