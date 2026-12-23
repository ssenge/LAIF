"""Inequalities (I1)-(I3) of growth-discounted-memory.md at gamma = GB (default 0.175). Usage: growth_discounted_memory.py [GB [cells]].
Upper bounds: every sum/sup is taken with one-sided grids, tables of J and j are rounded outward from ball arithmetic,
the remaining double precision operations (+,-,*,/,sqrt,exp,cos,log, relative error < 1e-14 each) are covered by margins 1e-10."""
import sys,numpy as np
from flint import arb,ctx
ctx.prec=100
g=float(sys.argv[1]) if len(sys.argv)>1 else .175
u=1+1e-10; l=1-1e-10; PI=np.pi; P0=(2*PI)**-.5; P1=PI**-.5; P2=2*P1; KC=2**.5/(1+g); R2=2**.5
# ---- tables: J(w)=(1+w^2)atan w-w, j(t)=t-sin t cos t
def tab(xs,f):
    v=[f(arb(float(x))) for x in xs]; return np.array([float(a.lower()) for a in v])*(1-1e-13),np.array([float(a.upper()) for a in v])*(1+1e-13)
wg=np.logspace(-7,7,280001); Jl,Ju=tab(wg,lambda w:(((1+w*w)*w.atan()-w)/arb.pi()).sqrt())
tg=np.concatenate([[1e-9],np.logspace(-8.9,np.log10(1.58),60001)]); jl,ju=tab(tg,lambda t:t-t.sin()*t.cos())
def Gu(y): i=np.searchsorted(Jl,y*u); assert (i<len(wg)).all(); return wg[i]*u            # >= inverse of sqrt(J/pi)
def Gl(y): i=np.searchsorted(Ju,y*l,side='right')-1; return np.where(i<0,0.,wg[np.maximum(i,0)])*l
def jU(t): return ju[np.minimum(np.searchsorted(tg,t*u),len(tg)-1)]
def jL(t): i=np.searchsorted(tg,t*l,side='right')-1; return np.where(i<0,0.,jl[np.maximum(i,0)])
xi=np.concatenate([np.linspace(0,3,30001),np.linspace(3,60,57001)[1:]]); Jx=np.concatenate([[0.],tab(xi[1:],lambda w:(1+w*w)*w.atan()-w)[0]])
# ---- statics
al=np.linspace(0,PI/2,400001); C=np.maximum(np.cos(al),0); Sn=np.sin(al); s1,s0,t1=C[:-1]*u,C[1:]*l,Sn[1:]*u   # s in [s0,s1], tau<=t1
Bstar=s0**2-t1*np.sqrt(1+t1**2/2+2*s1*t1/PI)
def static(k1,mh):                                          # bounds of rho^ and tau^ ; None if excluded
    B=np.maximum(0,np.maximum(Bstar,s0**2-R2*s1*mh-np.sqrt(1.5)*t1**2)); ph=s1-(1+k1)*(1+g*B)/(1+g)+1e-9; ok=ph>=0
    if not ok.any(): return None
    ph=ph.reshape(-1,1000).max(1); t=t1.reshape(-1,1000).max(1); o=ph>=0; return ph[o]/P1*u,t[o]      # pairs: at each time (rho,tau) <= one of them
def widths(dl): return (3*dl**2/P0)**(1/3)*u,4*P0*(1.5*dl**2/P0**2)**(1/3)*u
def vd(cw,d):
    f=d/cw/PI*l
    if f*(PI/2-2/60)<=1.0001: return None
    return max(0.,(xi[1:]**2-f*Jx[:-1]).max())*u
def comb(r,dl):                                             # suprema over the pairs of r+b, r+b', (r sqrt(phi0(r+b))+delta)^2
    b,bp=widths(dl); return (r+b).max(),(r+bp).max(),((r*np.sqrt(P0*(r+b))+dl)**2).max()*u
def velo(k1,k2,rho,dl,lam,d):                               # rho, dl: arrays over the pairs
    w,wp,e=comb(rho/(KC*(1+k1))*u,dl); kp=k2/(1+k2)*u; cw=(2*kp+P0*wp/(1-lam))*u; v=vd(cw,d)
    return None if v is None else (P2/(1-d)*u,np.sqrt(2+4*P0*w/lam)/(1-d)*u,(2*kp+v*cw)/P2*u,wp,e)
def Sst(h,rho,V): return (np.sqrt(V[0]*h*(rho*(1+h)+V[2]*h))+V[1]*rho*(1+h))*u
# ---- share of species that grew in the last h units; deficit; width
hs=np.concatenate([np.linspace(0,1,201)[1:],np.linspace(1,16,601)[1:]]); h0=np.concatenate([[0.],hs[:-1]])
def share(T,r,dl):
    c=np.where(T<1.57,np.cos(np.minimum(T,1.57))*l,1e-9)[:,None]; x=np.exp(hs)[:,None]; w=(x*r+(3*x*x*dl**2*c/P0)**(1/3)).max(1); c=c[:,0]
    return np.where(T<1.57,np.minimum(.5,P0*(P0*T+w)/c*u),.5)
def deficit(a,Pl): return ((np.exp(-a*h0)-np.exp(-a*hs))*(.5-Pl)).sum()*l-1e-10
def width(k1,k2,rho,tau,dA,lam,d,aa):
    dl=np.minimum(g*np.sqrt(.75)*tau*u,dA); V=velo(k1,k2,rho,dl,lam,d)
    if V is None: return []
    T=hs*Gu(Sst(hs,rho.max(),V)/hs)*u; Pl=share(T,rho/(KC*(1+k1))*u,dl); N=np.minimum(1,np.sqrt(jU(np.minimum(T,1.5708))/PI)+tau.max())*u; q4=8*g*(1+k2)**2/(1+g)**2*u; out=[]
    for a in aa:
        x=1-q4*(1-deficit(a,Pl))
        if x<=1e-6: continue
        D=(1-np.sqrt(x*l))/2*u; hh=np.log(1/D)/a*l; e=np.linspace(0,12,1201); Nn=N[np.minimum(np.searchsorted(hs,hh+e[1:]),len(hs)-1)]
        Nn=np.where(hh+e[1:]>hs[-1],1.,Nn)
        ps=np.exp(-(1-a)*(hh+e[:-1]))*(1-np.exp(-a*e[1:]))*Nn; out.append((D/(KC*(1+k1))*max(ps.max(),np.exp(-(1-a)*(hh+12)))*u,a,D,lam,d))
    return out
# ---- overlap
def M(rho,V,lam,n=240,ns=1200,maj=False,Sf=None):
    e1=2*V[4]/lam; e2=P0*V[3]/lam; h=14*(np.arange(n+2)/n)**2; x=(np.arange(ns+1)/ns)**1.5; Sf=Sf or (lambda h:Sst(h,rho,V)); tot=0.
    def psi(h,S,up):
        t=h*(Gu(S/h*u)*u if up else Gl(S/h*l)*l)
        if maj: J=t**3*2/3
        else: t=np.minimum(t,PI/2*u if up else PI/2*l); J=jU(t) if up else jL(t)
        return np.sqrt(J/(2*PI)+e1+e2*t*t)*(u if up else l)
    for i in range(1,n+1):
        S=x*Sf(h[i]); A=psi(h[i],S[1:],1)*np.exp(-h[i-1])*u; Bq=psi(h[i+1],S[:-1],0)*np.exp(-h[i])*l if i<n else 0.
        tot+=np.sum(np.maximum(A-Bq,0)*np.diff(S))
    A0=Sf(14.)/14*1.0; gg=Gu(np.array([A0]))[0]                      # h>14: S*(h) <= A0 h (S*(h)/h decreases), theta <= h g, Psi <= h^(3/2)(..)^(1/2)
    # int_{h>14} e^-h Psi dS <= int e^-h Psi S* dh ; int_14^oo h^(5/2) e^-h dh < 14^(5/2) e^-14 /(1-2.5/14)
    return (tot*u+A0*np.sqrt(gg**3/(3*PI)+e1+e2*gg*gg)*14**2.5*np.exp(-14)/(1-2.5/14))*u*u
LAM=(.03,.06,.1,.2,.3,.5,.7); DD=np.concatenate([np.arange(.03,.3,.015),np.arange(.3,.9,.04)]); AA=(.05,.07,.1,.12,.15,.2,.25,.3,.35,.4,.45,.5,.6,.7,.8,.9)
Q0,DL0,A00,H0=.01,3e-6,.07,3.
def Mfast(rho,V,lam): return M(rho,V,lam,60,60)
def cell(k1,k2,log=False,N=40):
    mh,dA=9.,9.; st=0
    while st<N:
        st+=1; s=static(k1,mh)
        if s is None: return 'excluded',st,None
        rho,tau=s; rm=rho.max(); q=rm+k2/P1
        if q<=Q0 and dA<=DL0: return 'small q',st,q
        om,od=mh,dA
        W=[x for lam in LAM[:4] for d in DD[::1] for x in width(k1,k2,rho,tau,dA,lam,d,AA)] if dA>1e-8 else []
        if W: dA=min(dA,min(W)[0])
        dl=np.minimum(dA,g*np.sqrt(.75)*tau*u); best=(9.,)
        if dl.max()<.06:
            for lam in LAM[3:]:
                for d in DD:
                    V=velo(k1,k2,rho,dl,lam,d)
                    if V is not None:
                        m=Mfast(rm,V,lam)
                        if m<best[0]: best=(m,lam,d,V)
            if best[0]<9: mh=min(mh,M(rm,best[3],best[1]))
        if log: print('    st %d rho %.5f tau %.4f delta %.2e m %.5f'%(st,rm,tau.max(),dA,mh),(min(W)[1:] if W else ''),best[1:3],flush=True)
        if mh>om*.999 and dA>od*.99: return 'FAIL',st,None
    return 'FAIL',st,None
def small():                                                # (I3): q <= Q0
    G0=g/(1+g)*(1+1.5**.5); A=(1+P1*Q0)*R2*g/(1+g)*u; assert .5-(1+P1*Q0)*G0>0; best=9
    def vq(lam,d):
        r=Q0/KC*u; b,bp=widths(DL0); wp,e=(r+bp)*u,(r*np.sqrt(P0*(r+b))+DL0)**2*u; cw=(max(2*P1,P0/(KC*(1-lam)))*Q0+P0*bp/(1-lam))*u; v=vd(cw,d)
        if v is None: return None
        E=(1+v*max(1,P0/(KC*P2*(1-lam)))+v*P0*bp/(P2*(1-lam)*Q0))*u; c=P2/(1-d)*u; sp=np.sqrt(2+4*P0*(r+b)/lam)/(1-d)*u
        return (c,sp,E,wp,e),lambda h:(np.sqrt(c*E*Q0*h*(1+h))+sp*Q0*(1+h))*u
    for lam in (.5,.6,.7,.8):
        for d in np.arange(.04,.2,.01):
            z=vq(lam,d)
            if z: best=min(best,(M(Q0,z[0],lam,60,60,True,z[1]),lam,d)) if best!=9 else (M(Q0,z[0],lam,60,60,True,z[1]),lam,d)
    lam,d=best[1:]; V,Sf=vq(lam,d); m=M(Q0,V,lam,400,4000,True,Sf); r1=A*m/(P1*Q0)*u
    print('(I3a) lam %.2f d %.2f  A M\'(q0)/(phi1 q0) <= %.4f'%(lam,d,r1)); assert r1<1
    bd=0
    for lam in LAM[:4]:
        for d in DD:
            z=vq(lam,d)
            if z is None: continue
            T=hs*Gu(z[1](hs)/hs)*u; Pl=np.where(hs<=H0,share(T,np.array([Q0/KC*u]),np.array([DL0])),.5); bd=max(bd,(deficit(A00,Pl),lam,d)) if bd else (deficit(A00,Pl),lam,d)
    q4=8*g*(1+P1*Q0)**2/(1+g)**2*u; w=A00/KC*2**(-1/A00)*u
    print('(I3b) lam %.2f d %.3f deficit >= %.4f, 4K^2g(1-deficit) <= %.4f, a0 2^(-1/a0)/K_c <= %.3e < delta0'%(bd[1],bd[2],bd[0],q4*(1-bd[0]),w)); assert q4*(1-bd[0])<1 and w<DL0 and H0*A00*2.2<=.5 and 2.2*np.log(2)>1.5
if __name__=="__main__":
    ks=.0100
    while static(ks,9.) is not None: ks+=1e-5                 # so kappa < ks in every limit system
    print('gamma <= %.4f: kappa_s < %.5f, 4K^2 gamma <= %.4f'%(g,ks,8*g*(1+ks)**2/(1+g)**2)); small()
    ncell=int(sys.argv[2]) if len(sys.argv)>2 else 60; ed=ks*np.arange(ncell+1)/ncell; bad=0
    for i in range(ncell):
        z=cell(ed[i],ed[i+1],log=len(sys.argv)>3); bad+=z[0]=='FAIL'; print('(I2) kappa in [%.6f,%.6f]: %s after %d stages'%(ed[i],ed[i+1],z[0],z[1]),'' if z[2] is None else 'q <= %.5f'%z[2],flush=True)
    print('ALL HOLD' if not bad else 'FAILED cells: %d'%bad)
