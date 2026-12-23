"""Rigorous upper bounds for the inequalities (N1), (N2) of growth-velocity-comparison.md, gamma <= 1/8. Constants, the tables of
J(w) = (1+w^2) arctan w - w and j(t) = t - sin t cos t, and the exponentials are computed in ball arithmetic (python-flint) and
rounded outward. What remains (+, -, *, /, cubes and sqrt in double precision, relative error below 1e-15 each) is covered by the factors UP, LO."""
import numpy as np
from math import nextafter,inf
from flint import arb,ctx
ctx.prec=140
up=lambda x: nextafter(float(arb(x).upper()),inf)
dn=lambda x: nextafter(float(arb(x).lower()),-inf)
EPS=1e-11; UP=1+EPS; LO=1-EPS; PI=arb.pi(); G=arb(1)/8; KC=arb(2).sqrt()/(1+G)
P0=1/(2*PI).sqrt(); P1=1/PI.sqrt(); P2=2*P1; C0=arb('0.264'); H=14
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
def const():
    kap=arb(2).sqrt()/KC-1; out=[]
    for bd in ('0.4041','0.2783','0.2651','0.2640'):
        K=KC*(1+kap); disc=1-4*K*K*G; disc=arb(0) if disc.contains(0) or disc<0 else disc
        D=(1-disc.sqrt())/(2*K*G); c=K*G/((1-K*G/arb(2).sqrt())*(1-arb(2).sqrt()*G*D)); assert c<arb(bd),(c,bd); kap=arb(bd)**2/4; out.append(up(c))
    return out
if __name__=="__main__":
    import sys
    print('c0 <=',const()); qs=C0*C0/(4*P1); assert qs<arb('0.0309'); q0=.005
    m=M(q0,.7,.08,True); R=up(C0*arb(m)/(P1*arb(q0))); print('(N1) c0 M\'(q0)/(phi1 q0) <= %.4f'%(R+5e-5),flush=True); assert R<.98
    qb=.0309; k=1; w=0
    while qb>q0:
        m=M(qb,.7,round(.05+3.5*qb,4),False); assert m<dn(C0/2); F=up((C0*arb(m)-arb(m)**2)/P1); w=max(w,F/qb)
        print('(N2) q_%d = %.5f  M <= %.5f  F/q <= %.4f'%(k,qb,m+5e-6,F/qb+5e-5),flush=True); assert F<qb*.99
        nq=round(F*1.002+5e-6,5); assert F<nq<qb; qb=nq; k+=1
    print('all inequalities hold, points:',k-1,' last bound below q0, largest F/q <= %.4f'%(w+5e-5))
