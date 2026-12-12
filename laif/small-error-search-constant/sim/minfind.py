"""Worst-case minimum finding with failure probability eps: recursion on a random subset plus
zero-error find-all under a promise.

MinFind(S, eps):
  R = ceil(ln(2/eps) / lam), lam = -ln(1-f)
  if |S| <= R: query every item (|S| queries), return the minimum
  Z = uniform random subset of S of size m = ceil(f |S|);  y = MinFind(Z, eps/2)
  On S \\ Z, marked = items with value < value(y). Exact Grover with assumed counts R, R-1, ..., 1,
  crossing out found items (zero error when at most R items are marked).
  Return the minimum of y and the found items (one value query per found item).
Failure only if the recursive call fails or more than R items of S lie below min(Z);
P(more than R) <= prod_{i<R} (n-m-i)/(n-i) <= (1-f)^R <= eps/2.

Checks: (1) exact hypergeometric tail against (1-f)^R; (2) worst-case query count Q(n, eps) from the
recursion (independent of the random choices) against c_f sqrt(n ln(1/eps)), c_f = (pi/2) sqrt(1-f) /
(sqrt(lam) (1 - sqrt f)); (3) Monte Carlo of the classical skeleton (exact Grover modelled as: success
certain when the assumed count equals the true count, otherwise success with probability 1/2, which the
correctness argument does not use); (4) optimal f.
Usage: python minfind.py
"""
import math, random
from functools import lru_cache

def grover_cost(n, a):
    """Exact search for a assumed marked among n [BHMT]: m = ceil(pi/(4 theta) - 1/2) oracle applications,
    theta = arcsin sqrt(a/n); the last one has a general phase and costs two queries, so m + 1."""
    if n <= 0 or a > n: return 0
    m = math.ceil(math.pi / (4 * math.asin(math.sqrt(a / n))) - 0.5)
    assert m <= math.pi / 4 * math.sqrt(n / a) + 0.5 + 1e-12
    return m + 1 if m >= 1 else 1

def cost(n, L2, f):
    """Worst-case value queries of MinFind on n items; L2 = ln(2/eps) at this level (log domain).
    Find-all crosses out every output, so the run with assumed count a has domain n' - (R - a);
    runs with a above their domain are skipped; if n' <= R the n' items are compared with y directly."""
    lam = -math.log(1 - f)
    R = math.ceil(L2 / lam)
    if n <= R:
        return max(n - 1, 0)
    m = math.ceil(f * n)
    rest = n - m
    if rest <= R:
        stage = rest
    else:
        stage = sum(grover_cost(rest - (R - a), a) for a in range(1, R + 1)) + R  # R comparisons
    return cost(m, L2 + math.log(2), f) + stage

def c_f(f):
    lam = -math.log(1 - f)
    return math.pi / 2 * math.sqrt(1 - f) / (math.sqrt(lam) * (1 - math.sqrt(f)))

def tail_exact(n, m, R):  # P(the R smallest items all avoid a uniform m-subset)
    p = 1.0
    for i in range(R):
        p *= (n - m - i) / (n - i)
    return p

def minfind_sim(vals, idx, eps, f, rng):
    """Classical skeleton; returns (index found, queries used)."""
    lam = -math.log(1 - f)
    R = math.ceil(math.log(2 / eps) / lam)
    n = len(idx)
    if n <= R:
        return min(idx, key=lambda i: vals[i]), max(n - 1, 0)
    m = math.ceil(f * n)
    perm = idx[:]; rng.shuffle(perm)
    Z, rest = perm[:m], perm[m:]
    y, q = minfind_sim(vals, Z, eps / 2, f, rng)
    if len(rest) <= R:
        return min(rest + [y], key=lambda i: vals[i]), q + len(rest)
    dom = rest[:]; found = []
    for a in range(R, 0, -1):
        if a > len(dom): continue
        q += grover_cost(len(dom), a)
        left = [i for i in dom if vals[i] < vals[y]]
        if left and (len(left) == a or rng.random() < 0.5):
            out = rng.choice(left)
        else:
            out = rng.choice(dom)          # unchecked output, crossed out anyway
        dom.remove(out); found.append(out)
    q += R
    best = min(found + [y], key=lambda i: vals[i])
    return best, q

if __name__ == "__main__":
    # (1) tail bound
    for n, m, R in [(100, 50, 10), (1000, 300, 25), (10 ** 6, 5 * 10 ** 5, 40)]:
        f = m / n
        assert tail_exact(n, m, R) <= (1 - f) ** R + 1e-15
    # (4) optimal f
    fs = [i / 1000 for i in range(50, 950)]
    fopt = min(fs, key=c_f)
    print(f"optimal f = {fopt:.3f}, c_f = {c_f(fopt):.4f};  c_(1/2) = {c_f(0.5):.4f}")
    assert abs(c_f(0.5) - 4.5548) < 1e-3
    # (2) worst-case cost against the asymptotic constant
    for N in [10 ** 6, 10 ** 8, 10 ** 10]:
        for L in [20, 100, 400]:
            eps = math.exp(-L)
            Q = cost(N, L + math.log(2), fopt)
            print(f"N={N:.0e} L={L}: Q/sqrt(N L) = {Q / math.sqrt(N * L):.4f}")
            assert Q <= 1.25 * c_f(fopt) * math.sqrt(N * L) + 10 * L * math.log2(N)
    # (3) Monte Carlo: failures counted against eps (moderate eps so failures are observable)
    rng = random.Random(1)
    N, eps, trials, fails, qmax = 2000, 0.05, 4000, 0, 0
    for _ in range(trials):
        vals = list(range(N)); rng.shuffle(vals)
        i, q = minfind_sim(vals, list(range(N)), eps, fopt, rng)
        fails += vals[i] != 0; qmax = max(qmax, q)
    print(f"Monte Carlo N={N} eps={eps}: failure rate {fails / trials:.4f}, max queries {qmax} = worst-case bound {cost(N, math.log(2 / eps), fopt)}")
    assert fails / trials <= eps and qmax <= cost(N, math.log(2 / eps), fopt)
