"""Rigorous bounds for growth-memory-identity.md: (N0) kappa_s and the range gamma <= 0.163, (N1), (N2) at gamma = GB.
Usage: growth_memory_identity.py [GB] (default 0.1716 > 3-2 sqrt2). The function M(q,lam,d) and its helpers are those of
sim/growth_velocity_comparison.py with K_c taken at GB: tables and exponentials in ball arithmetic, sums in double precision
with outward margins."""
import sys
import numpy as np
from math import nextafter,inf
from flint import arb,ctx
ctx.prec=140
up=lambda x: nextafter(float(arb(x).upper()),inf)
dn=lambda x: nextafter(float(arb(x).lower()),-inf)
EPS=1e-11; UP=1+EPS; LO=1-EPS; PI=arb.pi(); GB=sys.argv[1] if len(sys.argv)>1 else '0.1716'; G=arb(GB); KC=arb(2).sqrt()/(1+G)
P0=1/(2*PI).sqrt(); P1=1/PI.sqrt(); P2=2*P1; H=14
Ja=lambda w:(1+w*w)*w.atan()-w
ja=lambda t:t-t.sin()*t.cos()
wg=np.logspace(-7,7,1600001); T=[Ja(arb(float(w)))/PI for w in wg]
Rlo=np.array([dn(x.sqrt()) for x in T]); Rup=np.array([up(x.sqrt()) for x in T]); assert (np.diff(Rlo)>0).all() and (np.diff(Rup)>0).all()
tg=np.concatenate([[0.],np.logspace(-9,np.log10(1.58),200001)]); tj=[ja(arb(float(t)))/(2*PI) for t in tg]
jlo=np.maximum([dn(x) for x in tj],0); jup=np.array([up(x) for x in tj])
def Gup(y): i=np.searchsorted(Rlo,y*UP); assert (i<len(wg)).all(); return wg[i]                # J(w) >= pi y^2
def Glo(y): i=np.searchsorted(Rup,y*LO,side='right')-1; return np.where(i<0,0.,wg[np.maximum(i,0)])
C3u,C3l=up(1/(3*PI)),dn(1/(3*PI)); HPu,HPl=up(PI/2),dn(PI/2)
def J2(t,upper,maj):                                       # j(t)/(2 pi), or its majorant t^3/(3 pi)
    if maj: return t**3*(C3u if upper else C3l)
    if upper: return jup[np.minimum(np.searchsorted(tg,t),len(tg)-1)]
    return jlo[np.searchsorted(tg,t,side='right')-1]
def psi(h,S,b,r2,upper,maj):
    t=h*(Gup(S/h*UP)*UP if upper else Glo(S/h*LO)*LO)
    if not maj: t=np.minimum(t,HPu if upper else HPl)
    return np.sqrt(J2(t,upper,maj)+(b[1] if upper else b[0])*(t*t+(r2[1] if upper else r2[0])))*(UP if upper else LO)
W=np.arange(0,60.0001,.001); JW=[Ja(arb(float(w))) for w in W]
def M(q,lam,d,maj,n=600,ns=20000):
    q,lam,d=arb(q),arb(lam),arb(d); r=q/KC; b=P0*r/lam; s=(2+4*P0*r/lam).sqrt(); a1=2*P1; a2=P0/(KC*(1-lam)); cw=arb(max(up(a1),up(a2)))*q
    f=d/cw/PI; assert f*(PI/2-arb(2)/60)>1                 # w > 60: J >= (pi/2-2/w) w^2
    v=arb(max(0.,max(up(arb(float(W[i+1]))**2-f*JW[i]) for i in range(len(W)-1))))
    E=1+v*arb(max(1.,up(P0/(KC*P2*(1-lam))))); c=P2/(1-d); sp=s/(1-d); cE=up(c*E*q); spq=up(sp*q)
    bb=(dn(b),up(b)); r2=(dn(2*r*r),up(2*r*r)); Sst=lambda h:(np.sqrt(cE*h*(1+h))+spq*(1+h))*UP
    h=H*(np.arange(n+2)/n)**2; eu=[up((-arb(float(x))).exp()) for x in h]; el=[dn((-arb(float(x))).exp()) for x in h]; x=(np.arange(ns+1)/ns)**1.5; tot=0.
    assert h[n]==H and h[0]==0
    for i in range(1,n+1):
        S=x*Sst(h[i]); A=psi(h[i],S[1:],bb,r2,True,maj)*eu[i-1]*UP
        B=psi(h[i+1],S[:-1],bb,r2,False,maj)*el[i]*LO if i<n else 0.
        tot+=np.sum(np.maximum(A-B,0)*np.diff(S))
    a=(c*E*q).sqrt()+sp*q; g=arb(float(Gup(np.array([up(15*a/14)]))[0]))          # h > 14: S <= a(1+h)
    I=arb(14).gamma_upper(arb('2.5'))+arb(14).gamma_upper(arb('3.5'))            # integral of h^(3/2)(1+h)e^(-h) over h > 14
    return up(arb(float(tot))*(1+arb('1e-8'))+a*(g**3/(3*PI)+b*(g*g+2*r*r)).sqrt()*I)
def smax(g,N=20000):                                          # upper bound of max_s s/(1+g*max(B_s,0)), s = cos(alpha)
    best=arb(0); hb=PI/2/N
    for i in range(N):
        al=(hb*(2*i+1)/2)+arb(0,1)*hb/2; s,t=al.cos(),al.sin(); s=arb.min(s,arb(1)); t=arb.max(t,arb(0))
        B=s*s-t*(1+t*t/2+2*s*t/PI).sqrt(); B=arb.max(B,arb(0)); v=s/(1+g*B); best=arb.max(best,arb(v.upper()))
    return best
def main():
    g1=arb('0.163'); k1=arb(2).sqrt()*smax(g1); print('(N0) K_s(0.163) <= %.5f, 4 K_s^2 gamma <= %.5f'%(up(k1)+5e-6,up(4*k1*k1*g1)+5e-6)); assert 4*k1*k1*g1<1
    ks=(1+G)*smax(G)-1; qs=ks/P1; print('(N0) kappa_s(%s) <= %.6f, q* <= %.6f'%(GB,up(ks)+5e-7,up(qs)+5e-7),flush=True)
    a=arb(2).sqrt()*G/(1+G); G0=G/(1+G)*(1+(arb(3)/2).sqrt())
    def F(q,m,lin=False):                                      # Lemma 2: phi1 F = A m - 2 c m^2, increasing for m < A/(4c)
        q=arb(q); m=arb(m); A=(1+P1*q)*a; c=arb(1)/2-G0*(1+P1*q); assert c>0 and m<A/(4*c)
        return up((A*m-(0 if lin else 2*c*m*m))/P1)
    q0=.005; m=M(q0,.7,.08,True); R=F(q0,m,True)/q0; print('(N1) F\'(q0)/q0 <= %.4f'%(R+5e-5),flush=True); assert R<.99
    qb=(int(up(qs)*1e5)+1)/1e5; assert qs<arb(qb); k=1; w=0
    while qb>q0:
        m=M(qb,LAM,round(.05+DS*qb,4),False); f=F(qb,m); w=max(w,f/qb)
        print('(N2) q_%d = %.5f  M <= %.5f  F/q <= %.4f'%(k,qb,m+5e-6,f/qb+5e-5),flush=True); assert f<qb*.995
        qb=round(f*1.002+5e-6,5); k+=1
    print('all inequalities hold, points:',k-1,' last bound below q0, largest F/q <= %.4f'%(w+5e-5))
LAM,DS=float(sys.argv[2]) if len(sys.argv)>2 else .7,float(sys.argv[3]) if len(sys.argv)>3 else 3.5
if __name__=="__main__": main()
