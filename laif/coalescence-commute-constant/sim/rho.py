# Encloses rho_1 = int_0^inf e^{-s f(s)} (1+2f'(s)) ds, f(u) = 5/6+u/6+e^{2u}/6, by interval arithmetic:
# midpoint rule on [0,4] with an interval bound for the second derivative, and a bound for the tail s >= 4.
from mpmath import iv, mp
iv.dps=25
def parts(s):
    e=iv.exp(2*s); f=(5+s+e)/6; f1=(1+2*e)/6; f2=2*e/3; f3=4*e/3
    return iv.exp(-s*f), f+s*f1, 2*f1+s*f2, 1+2*f1, 2*f2, 2*f3
N=4000; tot=iv.mpf(0); err=iv.mpf(0); h=iv.mpf(4)/N
for i in range(N):
    m=(iv.mpf(2*i+1))*2/N
    E,p1,p2,w,w1,w2=parts(m); tot+=E*w
    S=iv.mpf([(iv.mpf(i)*4/N).a,(iv.mpf(i+1)*4/N).b])
    E,p1,p2,w,w1,w2=parts(S); err+=E*(w*(p1*p1-p2)-2*p1*w1+w2)
tail=iv.exp(-4*(iv.mpf(5)+4+iv.exp(8))/6)      # s>=4: J'=f+s f' >= 1+4f' >= 1+2f'
r=tot*h+err*h**3/24+iv.mpf([0,tail.b])
print("rho_1 in",r); print("1/rho_1 in",1/r)
assert r.a>iv.mpf('1.6235181').b and r.b<iv.mpf('1.6235182').a and (1/r).b<iv.mpf('0.6159465').a
