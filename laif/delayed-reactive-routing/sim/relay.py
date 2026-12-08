"""Exact simulation of README.md, Theorem 1: delayed reactive routing on two parallel Vickrey links.

Links 1, 2 from s to t: free-flow times tau and tau + delta, capacity nu each, point queues. Inflow rate u with
nu < u <= 2 nu on [0, T]. Rule: inflow at time theta goes to link 1 if g(theta - Delta) < 0 and to link 2 if
g(theta - Delta) > 0, where g = c_1 - c_2 = (q_1 - q_2)/nu - delta and q = 0 before time 0.
Everything is piecewise linear, so the run is exact in rational arithmetic (events: switches at zero + Delta,
zeros of g, queues reaching 0).
Asserted for every run:
  (1) consecutive zeros t_k of g are more than Delta apart, and the routing switches exactly at t_k + Delta;
  (2) Q = q_1 + q_2 <= u Delta + nu delta at all times, so the mean waiting time is at most Delta + nu delta / u;
  (3) over every full cycle [t_k, t_{k+1}], the time-average of |g| is at least (u - nu)^2 Delta / (2 nu (2u - nu));
  (4) mean travel time of the particles entering in [0, T] >= tau + (u - nu)^2 Delta / (2u(2u - nu)) - nu delta / u - err,
      with err = (cycle bound) * (u Delta + nu delta) / (u T) for the partial cycles at the ends;
  (5) for u = 2 nu: Q never decreases, and Q(T) >= 2 nu Delta - nu delta - eta with eta = 2 nu Delta / 10 after 30
      cycles (Theorem 1: Q tends to a value in [2 nu Delta - nu delta, 2 nu Delta + nu delta]).
Check (4) is asserted for the lower proxy tau + (integral of Q over [0, T]) / (u T) of the mean travel time.
"""
from fractions import Fraction as F
import random


def run(tau, delta, nu, u, D, T):
    q = [F(0), F(0)]; t = F(0)
    g = lambda: (q[0] - q[1]) / nu - delta
    zeros = []; route = 0           # g(-D .. 0) = -delta < 0: link 1 (index 0)
    switches = []                   # switch times still to come (zero + D)
    intQ = F(0); maxQ = F(0); intabsg = []  # per-cycle integrals of |g|
    Qprev = F(0); mono = True; zq = []
    cyc_int = F(0)
    while t < T:
        # rates under current route
        rate = [F(0), F(0)]
        for e in (0, 1):
            inflow = u if route == e else F(0)
            rate[e] = inflow - nu if (q[e] > 0 or inflow > nu) else F(0)
        # next event
        cand = [T]
        if switches: cand.append(switches[0])
        for e in (0, 1):
            if q[e] > 0 and rate[e] < 0: cand.append(t - q[e] / rate[e])
        gr = (rate[0] - rate[1]) / nu
        g0 = g()
        if gr != 0:
            tz = t - g0 / gr
            if tz > t: cand.append(tz)
        t1 = min(cand); h = t1 - t
        # integrals over [t, t1] of Q (linear) and |g| (linear, no sign change inside by construction)
        Q0 = q[0] + q[1]; Q1 = Q0 + (rate[0] + rate[1]) * h
        intQ += (Q0 + Q1) / 2 * h
        g1 = g0 + gr * h
        assert g0 * g1 >= 0
        cyc_int += (abs(g0) + abs(g1)) / 2 * h
        q = [q[0] + rate[0] * h, q[1] + rate[1] * h]
        assert min(q) >= 0
        t = t1
        maxQ = max(maxQ, q[0] + q[1])
        if q[0] + q[1] < Qprev: mono = False
        Qprev = q[0] + q[1]
        if g() == 0 and gr != 0 and (not zeros or zeros[-1] != t):
            if zeros: intabsg.append((zeros[-1], t, cyc_int))
            zeros.append(t); zq.append(min(q)); switches.append(t + D); cyc_int = F(0)
            want = 0 if gr > 0 else 1     # g rising means routing to link 1 at the zero
            assert route == want
        if switches and switches[0] == t:
            switches.pop(0); route = 1 - route
    return zeros, intabsg, intQ, maxQ, mono, q[0] + q[1], zq


if __name__ == "__main__":
    rng = random.Random(3); runs = 0; full = 0
    for _ in range(300):
        nu = F(rng.randint(1, 6)); u = nu + F(rng.randint(1, 60), 60) * nu   # nu < u <= 2 nu
        D = F(rng.randint(1, 40), 8); tau = F(rng.randint(1, 50), 4)
        delta = F(rng.randint(1, 30), 1000)
        cyc = D * (2 * u - nu) / (u - nu)                  # upper bound on a cycle length
        T = 30 * cyc
        if rng.random() < 0.3: u = 2 * nu
        cyc = D * (2 * u - nu) / (u - nu); T = 30 * cyc
        zeros, ints, intQ, maxQ, mono, QT, _ = run(tau, delta, nu, u, D, T)
        if u == 2 * nu:                                                              # (5)
            assert mono and 2 * nu * D - nu * delta - 2 * nu * D / 10 <= QT <= 2 * nu * D + nu * delta, (QT, D)
            full += 1
        assert len(zeros) >= 10
        for a, b in zip(zeros, zeros[1:]): assert b - a > D and b - a <= cyc          # (1)
        assert maxQ <= u * D + nu * delta                                            # (2)
        lowg = (u - nu) ** 2 * D / (2 * nu * (2 * u - nu))
        for a, b, I in ints: assert I >= lowg * (b - a)                              # (3)
        mean = tau + intQ / (u * T)                       # lower bound: fixed tau + queue time
        err = cyc * (u * D + nu * delta) / (u * T) * 2
        assert mean >= tau + (u - nu) ** 2 * D / (2 * u * (2 * u - nu)) - nu * delta / u - err   # (4)
        runs += 1
    print('ok', runs, 'runs,', full, 'with u = 2 nu')
