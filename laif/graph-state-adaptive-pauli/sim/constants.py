# Theorem A / Corollary B constants (assert-based).
# s* = ceil(n sqrt(c/d)) + 1, c = 2 ln 18 + 2 + ln d, makes 2 * 3^n * C(n,s) * (3 sqrt d)^n * (1-p)^{C(s,2)} <= e^{-n}
# with p = d/(n-1) <= 1/2. Fano in nats: N >= ((2/3) ln|R| - ln 2) / (ln 2 (s* + n e^{-n})),
# ln|R| >= (nd/2) ln((n-1)/d) - n ln(3 sqrt d) - ln 2. Baseline: counting bound ((2/3) ln|R| - ln 2)/(n ln 2).
import math
def sstar(n,d): return math.ceil(n*math.sqrt((2*math.log(18)+2+math.log(d))/d))+1
def lnfail(n,d,s):
    p=d/(n-1); assert p<=0.5
    lnC=math.lgamma(n+1)-math.lgamma(s+1)-math.lgamma(n-s+1)
    return math.log(2)+n*math.log(3)+lnC+n*math.log(3*math.sqrt(d))+math.comb(s,2)*math.log1p(-p) if s<5000 else \
           math.log(2)+n*math.log(3)+lnC+n*math.log(3*math.sqrt(d))+(s*(s-1)/2)*math.log1p(-p)
def lnR(n,d): return (n*d/2)*math.log((n-1)/d)-n*math.log(3*math.sqrt(d))-math.log(2)
def Nlow(n,d): return ((2/3)*lnR(n,d)-math.log(2))/(math.log(2)*(sstar(n,d)+n*math.exp(-n)))
def Ncount(n,d): return ((2/3)*lnR(n,d)-math.log(2))/(math.log(2)*n)
dmin=next(d for d in range(2,200) if sstar(10**8,d)<10**8); print("smallest d with s*<n at n=1e8:",dmin)
for n in [10**4,10**6,10**8]:
    for d in [16,64,256,1024]:
        if d**3*math.log(n)>n and d*d>n/10: continue
        s=sstar(n,d); assert s<n and lnfail(n,d,s)<=-n, (n,d)
        print(f"n={n:.0e} d={d} s*/n={s/n:.3f} N>={Nlow(n,d):.0f} counting>={Ncount(n,d):.0f} gain={Nlow(n,d)/Ncount(n,d):.2f}")
print("ok")
