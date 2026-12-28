"""Exponential growth of the absorption time at r = 1, seen in numbers.  usage: grow.py pair a b c lam k1 k2 ... | grow.py walk a b c lam
pair: E_S[tau], S = left half, enclosed by the exact dual pair system (caterpillar.dual): max_xy U <= E_S[tau] <= sum_edges U.
      U(x,y) = sum_t P(types at x,y differ at t). Leaves at one spine vertex are lumped (exact by symmetry).
walk: expected time of ONE dual walk from x = v_{3m-2} to the other half (v_{-1}), exact recursion with positive terms only, m up to several thousand."""
import sys, math
from caterpillar import spine, dual, half, barrier, logR
def walk(abc, m, l):
    a, b, c = abc; D = logR(a, b, l)+logR(b, c, l)+logR(c, a, l); per = [a, b, c] if D > 0 else [c, b, a]
    d = [per[i % 3] for i in range(3*m)]; k = lambda x, y: l/y+(1-l)/x     # rate from a vertex of degree x to one of degree y
    e = 0.; tot = 0.
    for i in range(3*m-1, -1, -1):
        lv = d[i]-(2 if i < 3*m-1 else 1)
        e = (1+lv*k(d[i], 1)/k(1, d[i])+(k(d[i], d[i+1])*e if i < 3*m-1 else 0))/k(d[i], d[i-1] if i else d[0])
        if i <= 3*m-3: tot += e
    n = 2*m*(a+b+c-3)+2; return n, tot*n, (m-1)*abs(D)
if __name__ == '__main__':
    abc = tuple(map(int, sys.argv[2:5])); l = float(sys.argv[5])
    if sys.argv[1] == 'pair':
        prev = None
        for k in map(int, sys.argv[6:]):
            d, D = spine(abc, k, l); L = len(d); (h,), n = dual(d, l, [half(L)]); b, _ = barrier(d, l)
            lo, hi = h; g = (math.log(lo)-prev[1])/(k-prev[0]) if prev else float('nan'); prev = (k, math.log(lo))
            assert lo >= math.exp((k-1)*D)/4
            print('%s lam %.4f m %3d n %6d | %.6e <= E_S[tau] <= %.6e | lo/n^3 %.3e | growth of ln(lo) per period %.4f, ln g %.4f' % (abc, l, k, n, lo, hi, lo/n**3, g, D), flush=True)
    else:
        for m in (10, 100, 500, 1000, 2000, 4000, 8000):
            n, t, lg = walk(abc, m, l); print('%s lam %.4f m %5d n %6d | E_x[walk reaches other half] %.4e steps | /n^3 %.3e | (m-1) ln g %.2f' % (abc, l, m, n, t, t/n**3, lg))
