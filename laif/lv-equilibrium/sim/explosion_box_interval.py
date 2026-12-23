"""Interval proof of case (c): for alpha in [1/2,1], c in [c0+0.1,1], c0 = sqrt(2/pi),
   -(log 2 - H(alpha)) - alpha*I(c) + max(d,0)^2/(4A) < 0, d = sqrt(alpha/2) c - c0 (1-alpha), A = alpha (1-c^2/2)/2 + (1-alpha)/pi.
All numbers are mpmath intervals with outward rounding. I(c) >= a c - a^2/2 - log Phi(a) - log 2 for every a."""
from mpmath import iv, mpf
iv.prec = 80
one, half = iv.mpf(1), iv.mpf(1)/2
c0, l2 = iv.sqrt(2/iv.pi), iv.log(2)
lo = lambda x: iv.mpf(x.a); hi = lambda x: iv.mpf(x.b)

def Phi(a):  # 1/2 + (2 pi)^(-1/2) sum (-1)^n a^(2n+1)/(n! 2^n (2n+1)); alternating, decreasing terms for 0<=a<=1
    s, t = iv.mpf(0), a
    for n in range(12):
        s += (-1)**n*t/(2*n+1); t = t*a*a/(2*(n+1))
    s += iv.mpf([-1, 1])*t/25
    return half + s/iv.sqrt(2*iv.pi)

def loss(al):  # log 2 - H(alpha), increasing on [1/2,1]
    return l2 + al*iv.log(al) + ((1-al)*iv.log(1-al) if (1-al).a > 0 else 0)

NA, NC = 500, 103
cs = [iv.mpf(k)/NC*(one-c0-one/10) + c0 + one/10 for k in range(NC+1)]       # c grid from c0+0.1 to 1
Ilow = []
for k in range(NC):              # I is increasing for c >= c0: use the left end
    c = cs[k]; a = iv.mpf((c-c0).mid)*iv.mpf(5)/2; a = iv.mpf(a.mid)
    Ilow.append(lo(a*c - a*a/2 - iv.log(Phi(a)) - l2))
worst = None
for i in range(NA):
    a0, a1 = half + iv.mpf(i)/(2*NA), half + iv.mpf(i+1)/(2*NA)
    L = lo(loss(a0)); s1 = iv.sqrt(a1/2)
    for k in range(NC):
        c1 = hi(cs[k+1]) if k < NC-1 else one
        rho = 1 - c1*c1/2
        A4 = min((4*(a*rho/2 + (1-a)/iv.pi)).a for a in (a0, a1))             # A is affine in alpha
        d = s1*c1 - c0*(1-a1)                                                 # increasing in alpha and c, positive here
        assert d.a > 0 and Ilow[k].a > 0 and A4 > 0
        v = hi(-L - lo(a0)*Ilow[k] + d*d/iv.mpf(A4))
        worst = v.b if worst is None or v.b > worst else worst
assert worst < 0
print("boxes", NA*NC, "largest upper bound", worst)
