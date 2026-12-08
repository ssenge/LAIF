"""Exact simulation for README.md, Theorem 5: m parallel links at full load.

m links with the same free-flow time tau and capacity nu, inflow u = m nu, information delay Delta. The routing
table A(t) holds a link with the smallest queue at time t; it changes only when another link is strictly cheaper,
and then to the lowest index among the cheapest. All particles entering at theta take C(theta) = A(theta - Delta).
Before time 0 the network is empty and A = link 0. Events (exact, rational): changes of A, changes of A + Delta,
queues becoming empty. Asserted on random instances:
  (1) Q = sum of the queues never decreases;
  (2) every holding of C (maximal interval with C constant) lasts at least Delta;
  (3) at the end, Q >= m (m - 1) nu Delta / 2 (Theorem 5);
  (4) at the end, Q is within 1% of (m - 1)(m + 2) nu Delta / 2, the value observed for 2 <= m <= 12;
  (5) at every event, each link other than C has a queue at most the smallest such queue plus m nu Delta
      (Lemma 7), and Q <= m^2 nu Delta (Theorem 5, upper bound).
"""
from fractions import Fraction as F
import random


def run(m, nu, D, T):
    u = m * nu
    q = [F(0)] * m; t = F(0); A = 0; C = 0; upcoming = []; starts = [F(0)]; mono = True; Qprev = F(0); spread = True; capped = True
    while t < T:
        while upcoming and upcoming[0][0] <= t:
            _, c = upcoming.pop(0)
            if c != C: C = c; starts.append(t)
        rate = [(u if j == C else 0) - nu if (q[j] > 0 or j == C) else F(0) for j in range(m)]
        best = min(range(m), key=lambda j: (q[j], rate[j], j))          # cheapest now, then right after
        if (q[best], rate[best]) < (q[A], rate[A]): A = best; upcoming.append((t + D, A))
        Q = sum(q)
        others = [q[j] for j in range(m) if j != C]
        if others and max(others) > min(others) + m * nu * D: spread = False                  # Lemma 7
        if Q > m * m * nu * D: capped = False                                                # Theorem 5 upper
        if Q < Qprev: mono = False
        Qprev = Q
        cand = [T] + ([upcoming[0][0]] if upcoming else [])
        for j in range(m):
            if q[j] > 0 and rate[j] < 0: cand.append(t - q[j] / rate[j])
            if j != A and rate[j] < rate[A] and q[j] > q[A]: cand.append(t + (q[j] - q[A]) / (rate[A] - rate[j]))
        t1 = min(cand); q = [q[j] + rate[j] * (t1 - t) for j in range(m)]; t = t1
    return sum(q), mono, starts, spread, capped


if __name__ == "__main__":
    rng = random.Random(7); runs = 0
    for _ in range(40):
        m = rng.randint(2, 12); nu = F(rng.randint(1, 5), rng.randint(1, 3)); D = F(rng.randint(1, 12), rng.randint(1, 4))
        Q, mono, starts, spread, capped = run(m, nu, D, 60 * m * D)
        assert spread and capped                                                          # (5)
        assert mono                                                                       # (1)
        assert all(b - a >= D for a, b in zip(starts, starts[1:]))                        # (2)
        assert Q >= m * (m - 1) * nu * D / 2                                              # (3)
        target = (m - 1) * (m + 2) * nu * D / 2
        assert abs(Q - target) <= target / 100, (m, float(Q / (nu * D)))                  # (4)
        runs += 1
    print('ok', runs, 'runs')
