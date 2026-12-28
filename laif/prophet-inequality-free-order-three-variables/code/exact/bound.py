"""Exact upper bound of M (Lemma 4) over a rational box.  Only integers and fractions.Fraction are used; no rounding.

NOTATION.  r,J in (0,1], theta in [0,1], s=s_2, z, xi, Y;  eps=rJ, l=1-J, lam=l-s, x=z+xi, y=Y*eps, q=s/r, c=z-eps-s.
CHARTS.  chart 0: coordinates (r,J,theta,q,z,xi,Y), s=rq, covers s<=3r.
         chart 1: coordinates (s,J,theta,p,z,xi,Y), r=sp, covers s>=3r (0<p<=1/3), q=1/p.
PARTS.   part 0: Y in [1,3], all pairs of Lemma 3.   part 1: Y=3, pi=0, pair (u*,A_2*), constraint (d) not used.

PROOF OF THE BOUND.  Suffix l / h = lower / upper bound on the box.  A point is admissible as in Lemma 4.

(0) Closed forms.  g = 1-J(1-r)(1-theta)  (increasing in r,theta, decreasing in J);
    h = r+(1-r)(1-J)(1-theta)  (increasing in r, decreasing in J,theta; so h>0 and "h>=0" is automatic).
    s+eps <= z <= lam = 1-J-s gives 2s<1.
(1) Contraction: z>=s+eps, z<=1-J-s, xi<=1-s-eps-z, and z>=r(q+J), solved for each variable.
(2) (b).  Let e=(1-r)(1-J)theta = d-h.  The bound for Phi(x) is d-h(1-x)=e+hx for x<=l, min(d,gx) for x>=l.  So (b) implies
    gx>=z or e+hx>=z, that is xi>=z(1-g)/g or xi>=(z(1-h)-e)/h.
(3) (d) likewise implies g(s+y)>=s+eps or e+h(s+y)>=s+eps, that is J(gY-1)>=q(1-g) (divide by r) or e+eps(hY-1)>=s(1-h).
(4) 3/4-1/(4g)-(1-r)theta/(4gr) = 3/4-N/4, N=(1+theta(1-r)/r)/g.  N is increasing in theta (the sign is that of (1-r)(1-J)/r),
    decreasing in r, increasing in J.  So the supremum is at (theta_l, r_h, J_l).
(5) With rho=2gz/lam, (2gz-lam)^2/(4g lam eps) = (z/eps) (rho-1)^2/(2rho); z/eps>=1+q/J; the last factor is monotone on each side of 1.
(6) s(2g-1)^2/(4g eps) = kappa q, kappa=(2g-1)^2/(4gJ); (2g-1)^2/(4g) decreases for g<=1/2 and increases for g>=1/2.
(7) In units of eps: u*=eps U, A_2*=z+eps a, U=max(0,[Y(l-x)-q]/(1-x),[Y lam-z/r]/(1-s)), a=max(0,[xi lam/eps+lam-z/r]/(1-s)).
    With V=Y-U:  V=min(Y,(z/r+YJ)/(1-s),(YJ+q)/(1-x)),  and with a'=1+xi/eps-a>=0:  r a'=B:=min(xi/J+r,(x+eps)/(1-s)).
    Without pi, G(U,a)=(g/lam)(zU+a(z+eps U))+h V r a'.  This is the G of (4).
(8) U,V are nondecreasing in Y (Lemma 3 (iv)), so G(U(Y),a) is nondecreasing in Y for each fixed a in [0,1+xi/eps]; use Y=Y_l.
(9) The slope of G in the second argument is D=g A_1/lam-h r V; A_1/lam>=T_1/J=rV for u>=u* and g>=h give D>=0.  Likewise the slope in
    the first argument is >=0 for A_2>=A_2*.  Hence without pi the minimum over the pairs is at (u*,A_2*).
    The constraint u*<=min(y,lam-z) is used here and in (11): it gives A_1=z+u<=lam for all pairs, so 1-A_1/lam>=0 and the pi-term is >=0.
(10) kappa q+(gz/lam)U+hBV >= kappa q+al(Y-V)+be V, al=(gz/lam)_l, be=(hB)_l.  If be>=al use V_l, q_l.  If be<al put V<=min(V0_h,(YJ_h+q)/(1-x)_l);
    the result is convex and piecewise linear in q with one kink: minimum at an end or at the kink.
(11) pi is used only if y<=c on the whole box, then y<=c<z<=lam.  pi-term = g(1-A_1/lam)R, R=max(0,1-Y A_2/lam)/(1-Y eps/lam).
    nu=max(z/lam,(x+eps)/(1-s))_h>=A_2*/lam; for t<=eps/lam<=nu, (1-Y nu)/(1-Y t) decreases in Y, so use Y_h.
     W1: pair (u*,A_2*) with pi.   W2: pair (min(y,lam-z),A_2*) with pi; the h-term is dropped (>=0).
     W3: pairs with second point A_2=max(A_2*,eps lam/y), or this value cut at x+eps (A_2-dagger in proof.md).  By (9), G there is at least its value at (u*, z+eps a2),
         a2=max(a,min((lam/Y-z)/eps,1+xi/eps)), which is bounded directly (h-term dropped) or as G(U,a)+(a2-a)D, at Y=Y_l by (8).
         (8) applies because a2<=1+xi/eps.  A negative k (the lower bound of the min) is never used: it enters only as max(as_,k), as_>=0,
         or as max(0,k-ash).
     The pi-term is >=0, so the bound without pi is always valid too; the smaller upper bound is returned.
"""
from fractions import Fraction as F
ZERO, ONE = F(0), F(1)
TQ = F(3, 4)

def bound(lo, hi, chart, part, neg, drop=''):
    """Return ('I', tag) if no admissible point lies in the box, else ('B', u) with M<=u on all admissible points of the box.
    neg = -margin: returns early as soon as u<=neg.  drop ('b' or 'd') ignores that constraint (negative tests only)."""
    a0l, Jl, tl, a3l, zl, xl, Yl = lo
    a0h, Jh, th, a3h, zh, xh, Yh = hi
    # None = +infinity (only for qh and Vh-type quantities)
    if chart == 0:
        rl, rh, ql, qh = a0l, a0h, a3l, a3h
        sl = rl*ql; sh = rh*qh
    else:
        sl, sh = a0l, a0h
        rl, rh = sl*a3l, sh*a3h
        ql = 1/a3h; qh = 1/a3l if a3l > 0 else None
    for _ in (0, 1):                                                        # (1)
        el = rl*Jl
        zl = max(zl, sl+el); zh = min(zh, 1-Jl-sl)
        if zl > zh: return 'I', 'z'
        Jh = min(Jh, 1-sl-zl)
        if rl > 0: Jh = min(Jh, zh/rl-ql)
        if Jl > Jh: return 'I', 'J'
        if chart == 0:
            if ql+Jl > 0: rh = min(rh, zh/(ql+Jl))
            if rl > 0: qh = min(qh, zh/rl-Jl)
            if rl > rh or ql > qh: return 'I', 'rq'
        else:
            sh = min(sh, zh-el)
            if sl > sh: return 'I', 's'
        xh = min(xh, 1-sl-el-zl)
        if xl > xh: return 'I', 'xi'
    if chart == 0: sh = min(rh*qh, zh)
    sh = min(sh, F(1, 2))
    if rh <= 0 or Jh <= 0 or zh <= 0: return 'I', '0'                        # eps>0, z>0 for admissible points
    eh = rh*Jh
    cr, ct = 1-rl, 1-tl                                                     # upper values of 1-r, 1-theta
    dr, dt = 1-rh, 1-th
    gl = 1-Jh*cr*ct; gh = 1-Jl*dr*dt                                        # (0)
    hl = rl+cr*(1-Jh)*dt; hh = rh+dr*(1-Jl)*ct
    if gh <= 0: return 'I', 'g'
    lh = 1-Jl-sl; ll = max(1-Jh-sh, zl)
    if lh <= 0: return 'I', 'lam'
    e1 = cr*(1-Jl)*th
    if drop != 'b':                                                         # (2)
        xl = max(xl, min(zl*(1-gh)/gh, (zl*(1-hh)-e1)/hh))
        if xl > xh: return 'I', 'b'
    if part == 0 and drop != 'd':                                           # (3)
        a = gh*Yh-1; a *= Jh if a > 0 else Jl
        if a < ql*(1-gh):
            a = hh*Yh-1; a *= eh if a > 0 else el
            if e1+a < sl*(1-hh): return 'I', 'd'
    res = TQ-(1+tl*dr/rh)/(4*(1-Jl*dr*ct))                                  # (4)
    if res <= neg: return 'B', res
    pl = 2*gl*zl/lh                                                         # (5)
    if pl > 1:
        res -= max(zl/eh, 1+ql/Jh)*(pl-1)**2/(2*pl)
    elif ll > 0:
        pu = 2*gh*zh/ll
        if pu < 1: res -= max(zl/eh, 1+ql/Jh)*(1-pu)**2/(2*pu)
    if res <= neg: return 'B', res
    if 2*gl >= 1: ka = (2*gl-1)**2/(4*gl*Jh)                                # (6)
    elif 2*gh <= 1: ka = (2*gh-1)**2/(4*gh*Jh)
    else: ka = ZERO
    kq = ka*ql
    if res-kq <= neg: return 'B', res-kq
    xx = zl+xl; xu = min(zh+xh, 1-sl-el)                                    # range of x
    osl, osh = 1-sh, 1-sl                                                   # range of 1-s; osl>=1/2
    o1, o2 = 1-xu, 1-xx                                                     # range of 1-x; o2>0 because xx<=x<1 if admissible
    if o2 <= 0: return 'I', 'x'
    al = pl/2
    be = hl*min(xl/Jh+rl, (xx+el)/osh)                                      # (7)
    as_ = max(ZERO, (xl*ll+el*ll-zh*Jh)/(osh*eh))
    if rl > 0: as_ = max(as_, (xl*ll/eh+ll-zh/rl)/osh)
    V0h = min(Yl, (zh/rl+Yl*Jh)/osl) if rl > 0 else Yl
    Vl = min(Yl, (zl/rh+Yl*Jl)/osh, (Yl*Jl+ql)/o2)
    Vh = min(V0h, (Yl*Jh+qh)/o1) if (o1 > 0 and qh is not None) else V0h
    Ul = Yl-Vh
    A1l = zl+el*Ul
    s1 = gl*A1l/lh
    if be >= al: E = kq+al*Yl+(be-al)*Vl                                    # (10)
    else:
        def f(Q):
            v = min(V0h, (Yl*Jh+Q)/o1) if o1 > 0 else V0h
            return ka*Q+al*Yl-(al-be)*v
        E = f(ql)
        if qh is not None: E = min(E, f(qh))
        Q = V0h*o1-Yl*Jh
        if Q > ql and (qh is None or Q < qh): E = min(E, f(Q))
    G0 = E+as_*s1
    out = res-G0
    if out <= neg or part == 1: return 'B', out
    yh = Yh*eh                                                              # (11)
    if yh > zl-eh-sh: return 'B', out
    R = 1-Yh*max(zh/ll, (xu+eh)/osl)
    if R <= 0: return 'B', out
    R = gl*R/(1-Yh*el/lh)
    Uhh = Yh-min(Yh, (zl/rh+Yh*Jl)/osh, (Yh*Jl+ql)/o2)
    W1 = G0+R*max(ZERO, 1-(zh+eh*Uhh)/ll)
    Ub = max(ZERO, min(Yl, (ll-zh)/eh))
    W2 = kq+al*Ub+as_*gl*(zl+el*Ub)/lh+R*max(ZERO, 1-(zh+yh)/ll)
    k = min((ll/Yh-zh)/eh, 1+xl/eh)
    W3 = kq+al*Ul+max(as_, k)*s1
    if el > 0:
        ash = max(ZERO, (xh*lh/el+lh-zl/rh)/osl)
        W3 = max(W3, G0+max(ZERO, k-ash)*max(ZERO, s1-hh*rh*Vh))
    return 'B', min(out, res-min(W1, W2, W3))
