import numpy as np
from math import log,exp
# (i) one species, Beverton-Holt contest Q=-log(1-b), burden m between cohorts: every alternating pair lies in the locally unstable range
for m in np.linspace(1.001,30,400):
    b0=1-1/m;r0=log(m)+m-1
    for w in np.linspace(0,b0,60)[:-1]:
        h=lambda b:-log(1-b)-m*b
        lo,hi=b0,1-1e-15
        for _ in range(200):
            c=(lo+hi)/2;lo,hi=(c,hi) if h(c)<h(w) else (lo,c)
        assert -log(1-lo)+m*w<r0+1e-12
# (ii) cannibalism f(y)=kap (a-y)^+ e^{-y}: 2-cycle iff |f'(y*)|>1
rng=np.random.default_rng(0);k=0
for _ in range(20000):
    a=rng.uniform(.1,15);kap=exp(rng.uniform(-3,3));f=lambda y:kap*max(a-y,0)*exp(-y)
    lo,hi=0,a
    for _ in range(80):
        c=(lo+hi)/2;lo,hi=(c,hi) if f(c)>c else (lo,c)
    y=lo;d=y*(1+a-y)/(a-y)
    if abs(d-1)<.02:continue
    x=0.
    for _ in range(2000):
        z=f(f(x))
        if abs(z-x)<1e-14:break
        x=z
    k+=1;assert (y-x>1e-4*y)==(d>1),(a,kap,d,x,y)
print("ok",k)
