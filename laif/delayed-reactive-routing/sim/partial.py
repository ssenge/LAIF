"""Exact simulation for README.md, Theorem 9: m >= 3 links (rule of Theorem 5) at load nu < u <= (m - 1) nu.

Asserted on random instances, exactly in rational arithmetic:
  (1) every holding of C lasts exactly Delta and the link C has an empty queue when its holding starts;
  (2) the exact mean waiting time of the particles entering in [0, k Delta] (a particle entering at offset r into a
      holding waits (u - nu) r / nu) equals (u - nu) Delta / (2 nu) for every k checked.
Also, for u = (m - 1/2) nu and m = 3, 4, it checks that some holding is longer than Delta, so the condition
u <= (m - 1) nu is needed.
"""
from fractions import Fraction as F
import random


def run(m, nu, u, D, T):
    q = [F(0)] * m; t = F(0); A = 0; C = 0; up = []; starts = [(F(0), F(0))]
    while t < T:
        while up and up[0][0] <= t:
            _, c = up.pop(0)
            if c != C: C = c; starts.append((t, q[C]))
        rate = [(u if j == C else 0) - nu if (q[j] > 0 or j == C) else F(0) for j in range(m)]
        best = min(range(m), key=lambda j: (q[j], rate[j], j))
        if (q[best], rate[best]) < (q[A], rate[A]): A = best; up.append((t + D, A))
        cand = [T] + ([up[0][0]] if up else [])
        for j in range(m):
            if q[j] > 0 and rate[j] < 0: cand.append(t - q[j] / rate[j])
            if j != A and rate[j] < rate[A] and q[j] > q[A]: cand.append(t + (q[j] - q[A]) / (rate[A] - rate[j]))
        t1 = min(cand); q = [q[j] + rate[j] * (t1 - t) for j in range(m)]; t = t1
    return starts


def mean_wait(starts, nu, u, T):
    # particles entering at theta in a holding starting at b with queue q0 wait (q0 + (u - nu)(theta - b)) / nu
    tot = F(0)
    for (b, q0), (e, _) in zip(starts, starts[1:] + [(T, None)]):
        e = min(e, T); h = e - b
        if h > 0: tot += u * (q0 * h + (u - nu) * h * h / 2) / nu
    return tot / (u * T)


if __name__ == "__main__":
    rng = random.Random(13); runs = 0
    for _ in range(60):
        m = rng.randint(3, 10); nu = F(rng.randint(1, 4)); D = F(rng.randint(1, 9), rng.randint(1, 3))
        u = nu + (m - 2) * nu * F(rng.randint(1, 20), 20)
        k = rng.randint(5, 40); T = k * D
        starts = run(m, nu, u, D, T)
        assert all(b - a == D for (a, _), (b, _) in zip(starts, starts[1:])), (m, u / nu)   # (1)
        assert all(q0 == 0 for _, q0 in starts)
        assert mean_wait(starts, nu, u, T) == (u - nu) * D / (2 * nu)                        # (2)
        runs += 1
    fails = 0
    for m in (3, 4):
        u = (m - 1) + F(1, 2); starts = run(m, F(1), u, F(1), F(40))
        fails += not all(b - a == 1 for (a, _), (b, _) in zip(starts, starts[1:]))
    assert fails == 2
    print('ok', runs, 'runs; condition needed in', fails, 'of 2 cases above (m - 1) nu')
