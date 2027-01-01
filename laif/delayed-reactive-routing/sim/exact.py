"""Exact check (rational arithmetic) of the turn recursion for m equal links at full load (units nu = Delta = 1)
against the event-driven simulator mlinks.py: starts of turns, expiry times and the limit (m-1)(m+2)/2 of the queue."""
import os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mlinks

for m in range(2, 17):
    N = 12 * m
    S = [None] + [F(n - 1) for n in range(1, m + 1)]                       # S_1..S_m
    e = [None] + [F(0)] * m + [F(m + j - 1) for j in range(1, m)]          # e_1..e_{2m-1}
    for n in range(m, N):
        assert e[n + 1] >= max(S[n], e[n]) and len(e) == n + m
        S.append(S[n] + 1 + (e[n + 1] - max(S[n], e[n])) / m)
        e.append(e[n + 1] + m)
    gaps = [e[n + 1] - e[n] for n in range(m + 1, N)]
    assert all(g == (2 if (n - 1) % (m - 1) == 0 else 1) for n, g in zip(range(m + 1, N), gaps)) if m > 2 else all(g == 2 for g in gaps)
    top = [S[n] - e[n] for n in range(2 * m - 1, N, m - 1)]                # lag before each gap of 2
    assert all(0 <= b <= (1 - F(1, m)) * a for a, b in zip(top, top[1:])) and 0 <= top[0] < 1
    Q, _, starts, _, _ = mlinks.run(m, F(1), F(1), S[N] - F(1, 1000))
    sim = [x for x in starts if x >= 0]
    assert sim[:N - 1] == S[1:N], (m, sim[:5], S[1:6])
    lim = F((m - 1) * (m + 2), 2); n = range(2 * m - 1, N, m - 1)[-1]
    QS = sum(e[n + i] - S[n] for i in range(1, m)) + max(e[n] - S[n], 0)
    assert lim - m * top[-1] <= QS <= lim and QS <= Q <= lim
    print(m, float(Q), float(lim), float(top[-1]))
print('ok')
