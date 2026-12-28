"""One case of caterpillar.py part 1: E[tau] of the ACTUAL process (built from the event list, leaves lumped by count) against the dual sandwich. usage: a b c k lam outward(0/1)"""
import sys
from caterpillar import spine, actual, dual, half
abc = tuple(map(int, sys.argv[1:4])); k = int(sys.argv[4]); l = float(sys.argv[5])
d, _ = spine(abc, k, l, bool(int(sys.argv[6]))); t, tmax, n = actual(d, l); ((lo, hi),), _ = dual(d, l, [half(len(d))])
assert lo*(1-1e-7) <= t <= hi*(1+1e-7)
print(d, 'n', n, 'lam', l, '%.5f <= E_S[tau] = %.5f <= %.5f, max over S %.5f' % (lo, t, hi, tmax))
