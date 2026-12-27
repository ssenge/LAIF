# Certified constants for Lemma 6 of FACTOR_THREE.md (python-flint, ball arithmetic). Every printed bound is rounded outwards.
from flint import arb, acb, ctx
ctx.prec=53
NA,NB,N1=900,450,60
up=lambda x: float(x.upper())*(1+1e-14)+1e-300 if float(x.upper())>0 else float(x.upper())*(1-1e-14)
lo=lambda x: -up(-x)
def box(a,b): return arb((a+b)/2,(b-a)/2*(1+1e-12)+1e-15)
pi=arb.pi(); s3=arb(3).sqrt(); cen=acb(2/s3,arb(-1)/10); r=((1/s3)**2+arb(1)/100).sqrt()   # |cen-1/sqrt3| = |cen-sqrt3|
arcs=[]; mu=0; marg=0; mabs=9
for i in range(NA):
    th=pi*(arb(2*i+1)/NA+arb(0,1.0000001/NA)); c=cen+r*acb(th.cos(),th.sin()); assert float(c.real.lower())>0
    m1=abs(c-1); m0=abs(c); a=c.arg()
    mu=max(mu,up(m1/m0)); mabs=min(mabs,lo(m0)); marg=max(marg,up(a),-lo(a))
    l=m0.log(); arcs.append((up(m1.log()),lo(l),up(a)))
print("mu",mu,"min|c|",mabs,"max|arg c|",marg)
hp=up(pi/2); worst={}; tail=-9; Dmax=0
def xlx(u0,u1): # upper bound of u log u /2 on [u0,u1] (convex)
    f=lambda u: 0.0 if u<=0 or u>=1 else up(arb(u)*arb(u).log()/2)
    return max(f(u0),f(u1))
for k in range(NB):
    b=(pi/2)*(arb(2*k+1)/(2*NB)+arb(0,1.0000001/(2*NB)))
    C,S=b.cos(),b.sin(); C2=C*C; S2=S*S
    c2l,c2u=max(0,lo(C2)),min(1,up(C2)); sl,su=max(0,lo(S2)),min(1,up(S2)); scl,scu=max(0,lo((2*b).sin()/2)),min(.5,up((2*b).sin()/2))
    M=max(L1+max(-c2l*l0,-c2u*l0)+max(scl*a,scu*a) for L1,l0,a in arcs)+1e-13
    D=min(1/(1-mu*min(1,up(S))),1/(mabs*(1-mu*min(1,up(C)))))*(1+1e-13); Dmax=max(Dmax,D)
    tail=max(tail,xlx(c2l,c2u)+xlx(sl,su)+up(pi/2)*scu+M+1e-13)
    for N in range(4,N1+1):
        P=arb(1)
        for j in range(1,N+1):
            g=(N/j-1)**2-1; P*=arb((1+(su if g>0 else sl)*g)*(1+1e-13)+1e-13)
        v=up((arb(N)*arb(M)).exp()*P.sqrt()*arb(D)); worst[N]=max(worst.get(N,0),v)
print("sup bound N=4..%d:"%N1,max(worst.values()),{N:round(worst[N],4) for N in (4,5,6,8,10,20,30,40,60)})
print("Dmax",Dmax,"sup H <=",tail,"bound for N>%d:"%N1,up(arb(Dmax)*(arb(N1+1)*arb(tail)).exp()))

assert mu < .7725 and mabs > .5727 and marg < .61834 and Dmax < 2.934 and max(worst.values()) < .3865 and tail < -.03658
