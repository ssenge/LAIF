"""Checks for README.md, Theorem 2 (exact limit for any load), with relay.run from relay.py.

With a = u - nu, the limit orbit (delta -> 0) has queues q_1 = q_2 = x* = a^2 Delta / nu at the zeros of g,
half-cycles of length u Delta / nu, and time-average of Q equal to a Delta u^2 / (2 nu^2), so the mean waiting time
is u a Delta / (2 nu^2). Asserted on random instances with small delta, exactly in rational arithmetic:
  (1) the smaller queue at the late zeros of g is within 0.02 x* + 4 nu delta of x*;
  (2) the late half-cycles have length within 0.02 u Delta / nu + 4 delta of u Delta / nu;
  (3) the time-average of Q over the second half of the run, divided by u, is within 3% + 4 delta of
      u a Delta / (2 nu^2).
"""
from fractions import Fraction as F
import random
import relay


def late_stats(tau, delta, nu, u, D, T):
    zeros, ints, intQ, maxQ, mono, QT, zq = relay.run(tau, delta, nu, u, D, T)
    zeros2, _, intQ2, _, _, _, _ = relay.run(tau, delta, nu, u, D, T / 2)
    return zeros, zq, (intQ - intQ2) / (T / 2)


if __name__ == "__main__":
    rng = random.Random(5); runs = 0; worst = [0.0, 0.0]
    for _ in range(60):
        nu = F(rng.randint(1, 4)); a = F(rng.randint(5, 95), 100) * nu; u = nu + a
        D = F(rng.randint(1, 16), 4); tau = F(1); delta = F(1, 10000)
        T = 80 * u * D / nu
        zeros, zq, avgQ = late_stats(tau, delta, nu, u, D, T)
        H = u * D / nu; xs = a * a * D / nu
        late = zeros[len(zeros) // 2:]
        for y in zq[len(zq) // 2:]: assert abs(y - xs) <= xs / 50 + 4 * nu * delta, (float(y), float(xs))  # (1)
        worst[0] = max(worst[0], abs(float(zq[-1] / xs) - 1))
        worst[1] = max(worst[1], abs(float((avgQ / u) / (u * a * D / (2 * nu * nu))) - 1))
        for z0, z1 in zip(late, late[1:]):
            assert abs((z1 - z0) - H) <= H / 50 + 4 * delta, (float(z1 - z0), float(H))          # (2)
        want = u * a * D / (2 * nu * nu)
        assert abs(avgQ / u - want) <= want * F(3, 100) + 4 * delta, (float(avgQ / u), float(want))  # (3)
        runs += 1
    print('ok', runs, 'runs; worst relative error of x*:', round(worst[0], 5), 'of the mean wait:', round(worst[1], 5))
