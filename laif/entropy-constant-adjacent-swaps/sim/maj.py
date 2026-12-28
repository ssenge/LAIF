# sharpened quadratic majorant K_tau (PROOF.md, "sharpened majorant"); works for floats and arb
import math,functools
from flint import arb
SHARP=lambda m,n: n==m and m>=8          # where tau>0 is used
def kap(m): return m/(2*(m-1))           # tau = kap*y for small y
def tau_of(m,n,Va,y1,y2): return (min(.3,kap(m)*math.sqrt(y1*y2)) if Va==1 else min(.3,.35*kap(m)*(y1+y2))) if SHARP(m,n) else 0.
def weights(m,t,c,tau):
    """eigenvalues k,ka,lam(sym. additive),lm(antisym. additive),s0(constants) of K_tau"""
    d=t/2-2*c*tau+c*tau*tau; e=(1-t)/2+2*c*tau+c*tau*tau; q,b,o=4*d*d,8*d*e,4*e*e
    ka=q-b/(m-2); return ka+2*o/((m-2)*(m-3)),ka,q+b/2-b/(m-2)-2*o/(m-2),q+b/2,4*(d+e)*(d+e)
@functools.lru_cache(None)
def c1(m,n):
    """double c1 with B_t(x,y)-M_2t(x,y)^2 >= c1 (x-y)^4/(x+y)^2 for all x,y>=0, checked in arb. U=((x-y)/(x+y))^2, sigma=2:
       1-(1-2t)U-(1-X(U))^{1/t} >= 4 c1 U^2,  X=-sum_{j>=1} binom(2t,2j) U^j"""
    if not SHARP(m,n): return 0.
    from verify import R
    t=R(m,n,raw=True).t; p=1/t; assert p>4; a=[]; b=arb(1)
    for j in range(1,8):
        b=b*(2*t-(2*j-2))*(2*t-(2*j-1))/((2*j-1)*(2*j)); a.append(-b); assert -b>0
    # near U=0: X>=a1U+a2U^2+a3U^3, (1-x)^p<=1-px+C2x^2-C3x^3+C4x^4 (p>4)
    C=[p,p*(p-1)/2,p*(p-1)*(p-2)/6,p*(p-1)*(p-2)*(p-3)/24]; X=[arb(0)]+a[:3 if m<10 else 7]
    mul=lambda f,g:[sum((f[i]*g[k-i] for i in range(len(f)) if 0<=k-i<len(g)),arb(0)) for k in range(len(f)+len(g)-1)]
    X2=mul(X,X);X3=mul(X2,X);X4=mul(X3,X); h=[arb(0)]*(4*len(X)-3)
    for q,s,co in ((X,1,C[0]),(X2,-1,C[1]),(X3,1,C[2]),(X4,-1,C[3])):
        for i,z in enumerate(q): h[i]=h[i]+s*co*z
    # 1-(1-2t)U-(...) = h(U)-(1-2t)U ; h[1]=p a1=1-2t exactly
    assert (h[1]-(1-2*t)).contains(0)
    c=float((h[2]/4).mid())*(1-1e-6); U0=.25
    def poly(U): return sum((h[i]*U**(i-2) for i in range(3,len(h))),h[2])-4*arb(c)
    while True:
        ok=all(poly((arb(i)+arb(.5)+arb(0,.5))*U0/50)>=0 for i in range(50))
        if ok:
            N=8000; r=(1/U0)**(1/N)
            for i in range(N):
                l,u=U0*r**i,min(1.,U0*r**(i+1)*(1+1e-12)); L=arb(l).sqrt(); M=(((1+L)**(2*t)+arb.max(1-L,arb(0))**(2*t))/2)**p   # M_2t^2 decreases in U
                if not 1-(1-2*t)*arb(u)-M>=4*arb(c)*arb(u)**2: ok=False; break
        if ok: return c
        c*=.995
        if c<1e-6: raise RuntimeError
