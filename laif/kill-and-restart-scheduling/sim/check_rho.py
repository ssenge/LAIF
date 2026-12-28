"""Support for Theorem G (CLOSE.md). (1) rho(0) = min (e^g-1)(2-e^{-g})/g^2 enclosed by interval subdivision. (2) search for periodic fluid schedules on the power-law
prior that beat rho: K classes of jobs, class with root-level q is raised to q' at cost (2q'-q) per unit mass, unfinished weight = sum of 1/q; none may get below rho."""
import math, random, sys
from mpmath import iv
def rho_interval():
    f = lambda g: (iv.exp(g)-1)*(2-iv.exp(-g))/g**2
    ub = f(iv.mpf('1.3125')).b
    # g <= 0.3: f >= 1/g > 3.3 ; g >= 6: (e^g-1)/g^2 > 11
    lo = iv.inf if hasattr(iv, 'inf') else 1e9; todo = [(0.3, 6.0)]; best = 1e9
    while todo:
        a, b = todo.pop(); v = f(iv.mpf([a, b]))
        if v.a >= ub - iv.mpf('1e-6').b or b-a < 1e-7: best = min(best, float(v.a)); continue
        m = (a+b)/2; todo += [(a, m), (m, b)]
    return best, float(ub)
def cost(K, steps, G):
    """steps = [(class, target)] in one period, targets relative; every class must end the period multiplied by G. Returns (int U dt)/(ln G)."""
    q = [None]*K
    for k, z in steps: q[k] = z/G            # state at the start of the period
    if any(x is None for x in q): return 9e9
    U = sum(1/x for x in q)/K; A = 0
    for k, z in steps:
        if z <= q[k]: return 9e9
        d = (2*z-q[k])/K; V = U + (1/z-1/q[k])/K; A += d*(U+V)/2; U = V; q[k] = z
    return A/math.log(G)
if __name__ == '__main__':
    lo, hi = rho_interval(); print('rho(0) in [%.7f, %.7f]' % (lo, hi)); assert 2.7283 < lo <= hi < 2.7284
    print('staggered, K = 5, 20, 80:', [round(min(cost(K, [(i, math.exp(g/100*i/K)) for i in range(K)], math.exp(g/100)) for g in range(100, 170)), 5) for K in (5, 20, 80)])
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); glob = 9e9
    for rep in range(12):
        K = rng.randint(1, 6); N = K*rng.randint(1, 2); cl = [i % K for i in range(N)]; rng.shuffle(cl); lG = 1.3*N/K
        x = sorted(rng.uniform(0, lG) for _ in range(N)); st = [[c, y] for c, y in zip(cl, x)]
        ev = lambda st, lG: cost(K, [(c, math.exp(y)) for c, y in st], math.exp(lG))
        b = ev(st, lG); s = .5
        for it in range(15000):
            t = [r[:] for r in st]; l2 = lG
            u = rng.random()
            if u < .15: l2 = max(.05, lG + s*rng.gauss(0, 1))
            elif u < .3 and N > 1: i, j = rng.sample(range(N), 2); t[i], t[j] = t[j], t[i]
            else: t[rng.randrange(N)][1] += s*rng.gauss(0, 1)
            r = ev(t, l2)
            if r < b: b, st, lG = r, t, l2
            elif it % 1500 == 1499: s *= .5
        glob = min(glob, b); print('K', K, 'steps', N, 'best', round(b, 5))
    print('best schedule found', glob); assert glob >= lo - 1e-9
