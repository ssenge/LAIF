"""Exact classical padded one-wise bound for Max-4AND and Max-5AND ([4, Theorem 2.11]).

k = 4: tau = 3/50, D_N' = point mass at w = 2 (mean 2), D_Y' = (1/2 at 0, 1/2 at 4).
k = 5: tau = 3/100, D_N' = (1/2 at 2, 1/2 at 3) (mean 5/2), D_Y' = (1/2 at 0, 1/2 at 5).
beta = max over p in [0, 1] of sum_w D_N(w) p^w (1-p)^(k-w), gamma = D_Y(k) = tau + (1 - tau)/2.
The maximum is taken exactly over the real roots of the derivative and the endpoints, and an
upper bound U with beta/gamma < U is asserted.
"""
import sympy as sp

p = sp.symbols("p", real=True)


def bound(k, tau, DNp, U):
    DN = {w: (1 - tau) * c for w, c in DNp.items()}
    DN[k] = DN.get(k, 0) + tau
    f = sp.expand(sum(c * p**w * (1 - p)**(k - w) for w, c in DN.items()))
    crit = [r for r in sp.Poly(sp.diff(f, p), p).real_roots() if 0 <= r <= 1] + [sp.Integer(0), sp.Integer(1)]
    beta = max(crit, key=lambda r: f.subs(p, r).evalf(50))
    bval = f.subs(p, beta)
    gamma = tau + (1 - tau) / 2
    ratio = (bval / gamma).evalf(30)
    # mean condition (one-wise): both remainders have mean k/2
    assert sum(w * c for w, c in DNp.items()) == sp.Rational(k, 2) and sum(DNp.values()) == 1
    assert ratio < U, (ratio, U)
    print(f"k={k}: beta/gamma = {ratio} < {U}")
    return ratio


bound(4, sp.Rational(3, 50), {2: sp.Integer(1)}, sp.Rational(11907, 100000))
bound(5, sp.Rational(3, 100), {2: sp.Rational(1, 2), 3: sp.Rational(1, 2)}, sp.Rational(6090, 100000))
