"""Rigorous upper bound for Q(lo,hi) in the inequality (N), gamma = 1/60, by ball arithmetic (python-flint) and outward rounding.
All chords d are certified a posteriori. The recursion for the tail functions runs in doubles: convolutions are
sums of nonnegative products (relative error <= (n+2) 2^-53), and the errors of S(2-S) and A+S-AS are covered by the factor
1+1e-15 and the term 1e-9. See growth-explicit-range.md, Section 5. Usage: growth_explicit_range.py [part parts]"""
import sys,time
from math import sqrt,exp,ceil,inf,nextafter
import numpy as np
from flint import arb,ctx
ctx.prec=90
up=lambda x: nextafter(float(arb(x).upper()),inf)
dn=lambda x: nextafter(float(arb(x).lower()),-inf)
G1=arb(1)/60; PI=arb.pi(); K=arb(2).sqrt(); F0=1/(2*PI).sqrt(); U=40
D=arb('1.46626'); assert K+K*G1*D*D<D
KAP=1/(1-K*G1*D); C0=K*G1/((1-G1)*(1-K*G1*D)); assert C0*C0<arb('6.3e-4')
L=.65; EDGES=(.2,.4,.65); LAM=arb('0.08'); DL=.004; NY=.03; Q=.92
third=arb(1)/3
def E0(a,ch):                                   # lower bound of E(a Y_u^+ - Y_t^+)_+^2, chord ch
    b=((1-a)**2+a*ch*ch).sqrt(); return a*a*(ch*(1-ch*ch/4).sqrt())**3*(1+a/b)/(3*PI)
def E0f(a,ch):
    b=sqrt((1-a)**2+a*ch*ch); return a*a*(ch*sqrt(max(0,1-ch*ch/4)))**3*(1+a/b)/(3*3.141592653589793)
def chord(a,lev):                               # a chord with E0 >= lev, certified; 1e9 (no bound) if none is found
    af,lf=float(a.mid()),float(lev.mid()); lo,hi=0.,1.4142
    if E0f(af,hi)<=lf*(1+1e-9): return 1e9
    for _ in range(60):
        m=(lo+hi)/2
        if E0f(af,m)<=lf: lo=m
        else: hi=m
    for s in (1e-13,1e-12,1e-11,1e-10,1e-9,1e-8):
        c=hi*(1+s)
        if E0(a,arb(c))>lev: return c
    return 1e9
class Case:
    def __init__(s,lo,hi): s.lo,s.hi,s.c=lo,hi,{}
    def d12(s,x):
        a=(-x).exp(); h=arb(s.hi); return min(chord(a/(1+G1),h),chord(a,(1+a)**2*h))
    def d(s,x):                                 # x a double; the bound is computed at x(1+1e-12) >= the true length
        if x not in s.c:
            X=arb(x)*(1+arb('1e-12')); v=min(up(n*arb(s.d12(X/n))/arb(s.hi)**third) for n in (1,2,3,4,6))
            if s.lo>0: v=min(v,up((2*X).sqrt()/arb(s.lo)**third))
            s.c[x]=v
        return s.c[x]
def ladder(C,lam,tol):
    out=[(lam,0)]
    while C.d(out[-1][0])>tol:
        r=1
        while C.d(out[-1][0]*2.0**-r)>Q*C.d(out[-1][0]): r+=1; assert r<200
        out.append((out[-1][0]*2.0**-r,r)); assert len(out)<99
    return out
class Tail:                                     # S[i] >= P(W>x) for all x >= x0+i h; 1 to the left of x0
    def __init__(s,x0,h,S): s.x0,s.h,s.S=x0,h,np.minimum(S,1.)
    def __call__(s,x):
        i=np.floor((x-s.x0)/s.h-1e-9).astype(int); return np.where(i<0,1.,s.S[np.clip(i,0,len(s.S)-1)])
R2=arb(2).sqrt()
def Qtail(x): return (x/R2).erfc()/2            # P(N>x)
assert 2*Qtail(arb(12))<arb('1e-31')
NG=int(ceil(23/DL))+2
LEAF=np.array([up(Qtail(arb(-9)+arb(i)*arb(DL)-arb('1e-11'))) for i in range(NG)])
def leaf(sd): return Tail(-9*sd,DL*sd,LEAF)
def conv(T,v,sd):
    h=DL*sd; k=int(ceil(12.001*v/h))+1; m=NG; x0=-9*sd
    G=T(x0+h*np.arange(-k,m+k)); rho=arb(h)/arb(v)
    q=[Qtail(rho*e) for e in range(k+2)]
    w=np.array([up(q[e]-q[e+1]) for e in range(k+1)]); w=np.concatenate([w[:k][::-1],w])   # cells e=-k..-1 mirror 0..k-1
    n=len(w); S=np.convolve(G,w[::-1],mode='valid')[:m]
    return Tail(x0,h,S*(1+(n+8)*2.3e-16)+1e-31*(1+1e-9))
def power(T,r):
    S=T.S
    for _ in range(r): S=np.minimum(S*(2-S)*(1+1e-15),1.)
    return Tail(T.x0,T.h,S)
def run(lo,hi,tol):
    C=Case(lo,hi); ed=(0.,)+EDGES; n=3; w=[(-arb(x)).exp() for x in ed[:-1]]; h3=arb(hi)**third; Vs=[]; cs=[]
    for i in range(n):
        di=C.d(ed[i+1]); ch=arb(di)*h3; cs.append(dn(1-ch*ch/2)); V=arb(up(arb(di)**2))
        for k in range(i): V=arb(max(up(V),up(w[k]/w[i]*(arb(C.d(ed[i+1]-ed[k]))**2-arb(C.d(ed[k+1]))**2))))
        Vs.append(up(V))
    lad=[ladder(C,ed[i+1]-ed[i],tol) for i in range(n)]
    N=sum((arb(2)**sum(r for _,r in l) for l in lad),arb(0)); lN=N.log(); lm=arb(max(l[-1][0] for l in lad))*(1+arb('1e-12')); dl=arb(max(C.d(l[-1][0]) for l in lad))
    rem=arb(0)
    if lo>0:
        for k in range(1,81):
            v=arb(min(up(dl),up((2*lm*arb(4)**(1-k)).sqrt()/arb(lo)**third))); t=v/R2*(2*(lN+k*arb(4).log()+U)).sqrt(); rem+=t
        rem+=2*t                                # terms with k>80 decrease by a factor <= .6
    else:
        assert hi<1e-24 and lm<arb('1e-5'); t6=arb(hi)**(arb(1)/6); lg=(1/arb(hi)).log()+(8*arb(n)).log()
        for k in range(1,81): t=arb('4.5')*(lm*arb(8)**(1-k))**third/R2*(2*(lN+k*arb(8).log()+U)).sqrt(); rem+=t
        rem+=2*t+arb('9.2')*t6/R2*(2*(lg+U)).sqrt()
        for k in range(80): t=arb(2)**-k*t6*(2*(lg+(k+1)*arb(4).log()+U)).sqrt(); rem+=t
        rem+=2*t
    rem=up(rem); Fs=[]
    for i in range(n):
        l=lad[i]; ds=[C.d(a) for a,_ in l]; m=len(l)-1; assert all(ds[k]<ds[k-1] for k in range(1,m+1))
        F=leaf(up(arb(ds[m])/R2))
        for k in range(m,0,-1): F=power(conv(F,up(((arb(ds[k-1])**2-arb(ds[k])**2)/2).sqrt()),up(arb(ds[k-1])/R2)),l[k][1])
        Fs.append(conv(F,up((arb(Vs[i])-arb(ds[0])**2/2).sqrt()),up(arb(Vs[i]).sqrt())))
    R=up(14*arb(max(Vs)).sqrt()); assert N*Qtail(arb(14))<arb('1e-18') and min(cs)>.9 and max(Vs)<10 and (lo>0 or dl*h3<arb('1e-9'))
    y=np.arange(0,int((R+rem)/min(cs)/NY)+2)*NY; z=np.arange(0,int(R/NY)+2)*NY; A=np.zeros((len(y),len(z)))
    for i in range(n):
        S=Fs[i](cs[i]*y[:,None]+dn(1/w[i])*z[None,:]-rem); A=A+S-A*S
    J=arb(up(arb(float((A.sum(1)*NY*((y+NY)**2-y**2)/2).sum()))*(1+arb('1e-11'))+arb('1e-9')))     # 1e-9: absolute rounding errors and the parts cut off
    ch=arb(C.d(L))*h3; th=2*(ch/2).asin(); c=1-ch*ch/2; g=(-arb(L)).exp()
    A1=R2/(6*PI)*(th/h3)**3+R2*(arb(C.d(L))**3*(1+1/LAM)/(3*PI*c)).sqrt(); fac=1-g*(1+LAM)
    q=C0*((g*A1+KAP*K*F0*J)/fac+KAP/R2/fac); return up(q),up(J),up(rem)
if __name__=="__main__":
    iv=[(1.5e-4,6.3e-4)]
    while iv[-1][0]>1e-24: iv.append((iv[-1][0]/6,iv[-1][0]))
    iv.append((0,iv[-1][0])); assert all(a[0]==b[1] for a,b in zip(iv,iv[1:]))
    p,P=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (0,1); worst=0
    for lo,hi in iv[p::P]:
        t=time.time(); q,J,rem=run(lo,hi,.001 if lo>0 else .002); worst=max(worst,q); print('%.3e %.3e Q<=%.5f J<=%.4f r<=%.4f %.1fs'%(lo,hi,q,J,rem,time.time()-t),flush=True); assert q<.965
    print('part',p,'of',P,'intervals',len(iv[p::P]),'of',len(iv),'max Q <=',worst)
