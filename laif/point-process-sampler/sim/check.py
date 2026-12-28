"""Point process sampler (every event stays for time 1) against the birth-death sampler (Exp(1) stay).
Usage: python sim/check.py exact | one | pair
"""
import sys
import numpy as np


def exact():
    import sympy as sp
    r, s, a, B = sp.symbols("r s a B", positive=True)
    E = sp.Symbol("E")                                   # stands for exp(-B r)

    def integrate(p):
        """int_0^r B exp(-B(r-s)) p(s) ds for a polynomial p, with E = exp(-B r)"""
        total, q, sign, power = 0, sp.expand(p), 1, 1
        while q != 0:
            total += sign * (q.subs(s, r) - q.subs(s, 0) * E) / power
            q, sign, power = sp.diff(q, s), -sign, power * B
        return total

    def solve(phi, deg):
        """polynomial v with v = phi + int_0^r B exp(-B(r-s)) v(1-s) ds"""
        c = sp.symbols("c0:%d" % (deg + 1))
        v = sum(ck * r**k for k, ck in enumerate(c))
        eq = sp.expand(v - phi - integrate(sp.expand(v.subs(r, 1 - s))))
        sol = sp.solve(sp.Poly(eq, r, E).coeffs(), c, dict=True)
        assert len(sol) == 1
        return sp.expand(v.subs(sol[0]))

    def variance_pp(h0, h1, h2):
        """observable h of the count on {0,1,2}: reward h1(2r-1)+h2(1-r) per step, h0 while empty"""
        phi = h1 * (2*r - 1) + h2 * (1 - r)
        g = solve(phi, 2)
        e = solve(sp.expand(2*phi*g - phi**2), 4)
        idle, cycle = 1/a, 1/a + solve(r, 2).subs(r, 1)
        assert sp.simplify(g.subs(r, 1) + h0 * idle) == 0
        return sp.factor(sp.simplify((e.subs(r, 1) + 2*h0*idle*g.subs(r, 1) + 2*h0**2*idle**2) / cycle))

    def variance_bd(h0, h1, h2):
        w = [1, a, a*B/2]
        z = sum(w)
        c0, c1 = w[0]*h0/z, (w[0]*h0 + w[1]*h1)/z
        return sp.factor(sp.simplify(2 * (c0**2 / (w[0]*a/z) + c1**2 / (w[1]*B/z))))

    mu = (a + a*B) / (1 + a + a*B/2)
    vp, vb = variance_pp(-mu, 1 - mu, 2 - mu), variance_bd(-mu, 1 - mu, 2 - mu)
    ratio = sp.simplify(vp / vb)
    claim = 2*(B**3 - a*B**2 + 3*B**2 + a**2*B + 3*a*B + 9*B + 3) / (3*(4*B**2 + a**2*B + 4*a*B + 12*B + 4))
    assert sp.simplify(ratio - claim) == 0
    at = {a: sp.Rational(1, 3), B: 6}
    print("target (3,1,3)/7: variances", vp.subs(at), vb.subs(at), " ess ratio", 1/ratio.subs(at))
    p = B / (1 + B)                                      # two independent bits with odds B: a = 2B
    h = (p**2, -p*(1 - p), (1 - p)**2)
    two = {a: 2*B}
    vp2 = solve_product(solve, r, B, h)
    vb2 = sp.simplify(variance_bd(*h).subs(two))
    assert sp.simplify(vp2 / vb2 - (B + 4)/6) == 0
    print("product observable of two independent bits: ratio (B+4)/6")


def solve_product(solve, r, B, h):
    import sympy as sp
    phi = h[1]*(2*r - 1) + h[2]*(1 - r)
    g = solve(phi, 2)
    e = solve(sp.expand(2*phi*g - phi**2), 4)
    idle = 1/(2*B)
    cycle = idle + solve(r, 2).subs(r, 1)
    assert sp.simplify(g.subs(r, 1) + h[0]*idle) == 0
    return sp.simplify((e.subs(r, 1) + 2*h[0]*idle*g.subs(r, 1) + 2*h[0]**2*idle**2) / cycle)


def cycles(rate, d, fixed, n, rng):
    """regeneration cycles from the empty state: (length, integral of the count vector)"""
    out = np.zeros((n, d + 1))
    for k in range(n):
        ends, y, t, area = [], [0]*d, 0.0, [0.0]*d
        while True:
            rates = [rate(y, i) for i in range(d)]
            total = sum(rates)
            birth = rng.exponential(1/total) if total > 0 else np.inf
            leave = min(ends)[0] if ends else np.inf
            dt = min(birth, leave - t)
            for i in range(d):
                area[i] += dt * y[i]
            t += dt
            if birth <= leave - (t - dt):
                i = rng.choice(d, p=np.array(rates)/total) if d > 1 else 0
                ends.append((t + (1.0 if fixed else rng.exponential()), i))
                y[i] += 1
            else:
                j = min(ends)
                ends.remove(j)
                y[j[1]] -= 1
                if not ends:
                    break
        out[k, 0], out[k, 1:] = t, area
    return out


def ess_ratio(rate, d, n, seed):
    dets = []
    for fixed in (True, False):
        c = cycles(rate, d, fixed, n, np.random.default_rng(seed + fixed))
        z = c[:, 1:] - c[:, 1:].mean(0) / c[:, 0].mean() * c[:, :1]
        blocks = [np.linalg.det(b.T @ b / len(b) / c[:, 0].mean()) for b in np.array_split(z, 40)]
        dets.append((np.linalg.det(z.T @ z / n / c[:, 0].mean()), np.std(blocks) / 40**.5))
    (p, dp), (b, db) = dets
    x = (b / p)**(1/d)
    return x, x/d * np.hypot(dp/p, db/b)


def one():
    B = 6.0
    f = [1, 2/B, 2, 0]
    x, e = ess_ratio(lambda y, i: f[y[0] + 1] / f[y[0]], 1, 200000, 1)
    print("target (3,1,3)/7: ess ratio %.4f +- %.4f, exact %.4f" % (x, e, 21/23))
    assert abs(x - 21/23) < 4*e and x + 3*e < 1


def pair():
    for B in (3.0, 30.0):
        f = {(0, 0): 1, (1, 0): 1/B, (0, 1): 1/B, (1, 1): 1}
        rate = lambda y, i: 0 if y[i] else f[tuple(v + (j == i) for j, v in enumerate(y))] / f[tuple(y)]
        x, e = ess_ratio(rate, 2, 60000, 2)
        claim = (12*(B + 1)/(B*B + B + 4))**.5
        print("pair, B = %g: ess ratio %.4f +- %.4f, exact %.4f" % (B, x, e, claim))
        assert abs(x - claim) < 4*e


if __name__ == "__main__":
    {"exact": exact, "one": one, "pair": pair}[sys.argv[1]]()
