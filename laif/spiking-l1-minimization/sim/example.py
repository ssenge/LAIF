"""Exact example: spike strength = threshold = 1, unit columns; the network is periodic and its l1 norm stays above OPT for ever."""
from fractions import Fraction as F
A = [[F(3, 7), F(2, 7), F(-6, 7)], [F(-6, 7), F(-2, 7), F(3, 7)], [F(-2, 3), F(-2, 3), F(-1, 3)], [F(2, 7), F(3, 7), F(6, 7)]]
b = [F(-1, 56), F(-3, 28), F(-9, 56)]
dot = lambda p, q: sum(x*y for x, y in zip(p, q))
assert all(dot(a, a) == 1 for a in A)
y, t, k, seen, ties, log = [F(0)]*3, F(0), [0]*4, {}, 0, []
while True:
    u = [dot(a, y) for a in A]; over = [i for i in range(4) if abs(u[i]) >= 1]
    if over:
        ties += len(over) > 1; i = max(over, key=lambda j: abs(u[j])); s = 1 if u[i] > 0 else -1
        y = [p-s*a for p, a in zip(y, A[i])]; k[i] += s; log.append((str(t), s*(i+1)))
        if tuple(y) in seen: t0, k0 = seen[tuple(y)]; break
        seen[tuple(y)] = (t, k[:]); continue
    dt = min(((1 if c > 0 else -1)-p)/c for p, c in ((u[i], dot(A[i], b)) for i in range(4)) if c); y = [p+q*dt for p, q in zip(y, b)]; t += dt
T = t-t0; x = [F(p-q)/T for p, q in zip(k, k0)]; assert [sum(x[i]*A[i][j] for i in range(4)) for j in range(3)] == b
print('spikes (time, neuron with sign):', log, '\nperiod', T, 'from', t0, 'rates', [str(q) for q in x], '|x|_1 =', sum(map(abs, x)), 'moments with several candidates:', ties)
assert sum(map(abs, x)) == F(1, 2) and ties == 0
z = [F(0), F(-33, 224), F(45, 224), F(-1, 28)]; v = [F(5, 2), F(-4), F(0)]
assert [sum(z[i]*A[i][j] for i in range(4)) for j in range(3)] == b and all(abs(dot(a, v)) <= 1 for a in A) and sum(map(abs, z)) == dot(b, v) == F(43, 112)
print('OPT = 43/112 (primal and dual solution agree), ratio', F(1, 2)/F(43, 112))
