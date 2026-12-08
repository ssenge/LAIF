"""Exact simulation for README.md, Corollary 8: a share p of the inflow follows the delayed table of Theorem 5, the
rest is split evenly over the m links (rate (1 - p) nu each). Full load u = m nu. The queue of the link C grows at
p (m - 1) nu, the others shrink at p nu while positive, so the queues follow Theorem 5 with nu replaced by p nu.
Asserted on random instances:
  (1) the final Q lies in [m (m - 1) p nu Delta / 2, m^2 p nu Delta], and Q never decreases;
  (2) the final Q equals Q of mlinks.run with capacity p nu (same trajectory), and is within 1% of
      (m - 1)(m + 2) p nu Delta / 2;
so the mean waiting time Q / (m nu) lies between p (m - 1) Delta / 2 and p m Delta.
"""
from fractions import Fraction as F
import random
import mlinks


def run(m, nu, D, T, p):
    q = [F(0)] * m; t = F(0); A = 0; C = 0; upcoming = []; mono = True; Qprev = F(0)
    while t < T:
        while upcoming and upcoming[0][0] <= t:
            _, c = upcoming.pop(0)
            C = c
        inflow = [(1 - p) * nu + (p * m * nu if j == C else 0) for j in range(m)]
        rate = [inflow[j] - nu if (q[j] > 0 or inflow[j] > nu) else F(0) for j in range(m)]
        best = min(range(m), key=lambda j: (q[j], rate[j], j))
        if (q[best], rate[best]) < (q[A], rate[A]): A = best; upcoming.append((t + D, A))
        Q = sum(q)
        if Q < Qprev: mono = False
        Qprev = Q
        cand = [T] + ([upcoming[0][0]] if upcoming else [])
        for j in range(m):
            if q[j] > 0 and rate[j] < 0: cand.append(t - q[j] / rate[j])
            if j != A and rate[j] < rate[A] and q[j] > q[A]: cand.append(t + (q[j] - q[A]) / (rate[A] - rate[j]))
        t1 = min(cand); q = [q[j] + rate[j] * (t1 - t) for j in range(m)]; t = t1
    return sum(q), mono


if __name__ == "__main__":
    rng = random.Random(11); runs = 0
    for _ in range(30):
        m = rng.randint(2, 8); nu = F(rng.randint(1, 4)); D = F(rng.randint(1, 8), rng.randint(1, 3))
        p = F(rng.randint(1, 9), 10)
        T = 60 * m * D
        Q, mono = run(m, nu, D, T, p)
        assert mono and m * (m - 1) * p * nu * D / 2 <= Q <= m * m * p * nu * D                # (1)
        Q2 = mlinks.run(m, p * nu, D, T)[0]
        assert Q == Q2, (float(Q), float(Q2))                                                   # (2)
        target = (m - 1) * (m + 2) * p * nu * D / 2
        assert abs(Q - target) <= target / 100
        runs += 1
    print('ok', runs, 'runs')
