"""Independent verifier for the small-y certificates (Section 6), different from the text's trial-point method.
Scaled: w=1+yZ, v=sqrt(y) nu, D^2=y d, S=y S^.  Region I: |w-1|<=Z0, |v|<=V0.  There (f-P)/y^2 is bounded below with the global one-sided Taylor bounds of (1+z)^a,
-Z^3 by chords on bands of Z; exact minimisation over Z (quadratic); over nu by strong convexity: R0(nu)+(ca/y)(nu-nu0)^2>=R0(nu0)-R0'(nu0)^2/(2 mu).
Left: polynomials in (d,S^) with ball coefficients, checked by Taylor shift on rectangles.  Region II (the rest): box machine of ind.py at both ends of y, plus a pad for the curvature in y.
usage: indloc.py m n sec"""
import sys,json,math,time,os,numpy as np
from flint import arb
from ind import params,emin,caps,boxes,wgrid,C1,lo,hi,f_,CD,HERE
from math import comb
def ball(a,b): a,b=arb(a),arb(b); return (a+b)/2+(b-a)/2*arb(0,1)
def pm(p,q):
    o={}
    for (a,b),x in p.items():
        for (c,d),y in q.items(): o[a+c,b+d]=o.get((a+c,b+d),arb(0))+x*y
    return o
def pa(*ps):
    o={}
    for p in ps:
        for k,x in p.items(): o[k]=o.get(k,arb(0))+x
    return o
def sc(p,c): return {k:x*c for k,x in p.items()}
def polypos(ps,m,tl=20):
    """at every admissible (d,S) at least one polynomial of the list is >=0 (all are lower bounds of the same function): the boxes left by one go to the next, bisected"""
    B=None; cnt=0; T0=time.time(); B=np.array([[0.,2.*m,0.,1.*m]])
    if len(ps)==1: return polypos1(ps[0],m,tl)
    for depth in range(26):
        for p in ps:
            B=polypos1(p,m,tl,once=B); cnt+=len(B)
            if not len(B): return True,None,cnt
        i=(np.arange(len(B)),np.where(B[:,1]-B[:,0]>2*(B[:,3]-B[:,2]),0,2)); mid=(B[i]+B[i[0],i[1]+1])/2; C=B.copy(); C[i]=mid; B[i[0],i[1]+1]=mid; B=np.concatenate([B,C])
        if time.time()-T0>tl: break
    return False,('left',len(B),B[0].tolist()),cnt
def polypos1(p,m,tl=20,nmax=3000000,once=None):
    """p(d,S)>=0 on 0<=d<=2S, S<=m, max phi^2<=m-1 ?"""
    n=max(k[0] for k in p)+1; l=max(k[1] for k in p)+1; A=np.zeros((n,l)); R=np.zeros((n,l))
    for (i,j),x in p.items(): A[i,j]=f_(x); R[i,j]=float((x-arb(A[i,j])).abs_upper())*(1+1e-9)+1e-15*abs(A[i,j])
    B=np.array([[0.,2.*m,0.,1.*m]]) if once is None else once; cnt=0; T0=time.time(); rest=[np.zeros((0,4))]
    while len(B):
        d1,d2,s1,s2=B[-20000:].T; X=B[-20000:]; B=B[:-20000]; cnt+=len(X)
        k=(d1<=2*s2)&((np.sqrt(d1)+np.sqrt(np.maximum(2*s1-d2,0)))/2<=math.sqrt(m-1)*(1+1e-9)); X=X[k]; d1,d2,s1,s2=X.T
        if not len(X): continue
        c=(d1+d2)/2; e=(s1+s2)/2; H=(d2-d1)/2; K=(s2-s1)/2; val=0; dev=0
        rad=sum(R[i,j]*d2**i*s2**j for i in range(n) for j in range(l))
        gd=0; gs=0
        for a in range(n):
            for b in range(l):
                co=sum(A[i,j]*comb(i,a)*comb(j,b)*c**(i-a)*e**(j-b) for i in range(a,n) for j in range(b,l))
                if a==b==0: val=co
                else: dev=dev+abs(co)*H**a*K**b; gd=gd+(abs(co)*H**a*K**b if a else 0); gs=gs+(abs(co)*H**a*K**b if b else 0)
        ok=val-dev-rad>=1e-12*np.abs(A).max(); Y=X[~ok]
        if once is not None: rest.append(Y); continue
        if len(Y):
            i=np.argmin(np.where(c<=2*e,val-rad,9e9))
            if c[i]<=2*e[i] and (math.sqrt(c[i])+math.sqrt(2*e[i]-c[i]))/2<=math.sqrt(m-1) and e[i]<=m and val[i]-rad[i]<0: return False,('neg',c[i],e[i],val[i],rad[i]),cnt
            if cnt>nmax or time.time()-T0>tl: return False,'budget',cnt
            sd=(gd>=gs)[~ok]; Y1=Y.copy();Y2=Y.copy(); ar=np.arange(len(Y)); ix=np.where(sd,0,2); mid=(Y[ar,ix]+Y[ar,ix+1])/2; Y1[ar,ix+1]=mid; Y2[ar,ix]=mid; B=np.concatenate([B,Y1,Y2])
    return (True,None,cnt) if once is None else np.concatenate(rest)
def cell(m,n,c1,V1,x,Z0=.1,V0=None,Nsub=4,tl=45,shift=None,N=40,multi=False,pt=20):
    ya,yb,q,val,p=x[:5]; V0=V0 or 1.05*math.sqrt(2*m*yb); T0=time.time(); em=emin(m); sharp=n==m and m>=8; kp=arb(m)/(2*(m-1)) if sharp else arb(0); al,e1,g=[arb(z) for z in q]; p=[arb(z) for z in p]; C=arb(c1); r0=params(m,n,0,0); t=r0.t; s=r0.s; nu=2/(2-s)
    # (4.2)/y^2
    ks=[ya+(yb-ya)*i/Nsub for i in range(Nsub+1)]; sl=math.inf; subs=[]
    for a,b in zip(ks,ks[1:]):
        Y=ball(a,b); r=params(m,n,kp*Y,c1); u=1+al*Y; hull=ball(min(1.,lo(u)),max(1.,hi(u))); T=kp*Y; s01=kp*kp*(8*C+16*C*C*T*T); subs.append((Y,r,u,T,b))
        for e in (em,arb(m*m-3*m+3)/(m-1)):
            w=(m-e)/(m-1); sl=min(sl,lo(-al*al/(2-s)*hull**(nu-2)-s01+p[0]+2*p[1]-p[2]/(m-1)+2*e*p[3]-2*e*p[4]/(m-1)+p[5]*w-g*g/(4*r.cs)*(2*e+2*w-4)))
    if not sl>0: return False,('4.2',sl)
    p[0]=p[0]-arb(.97*sl if shift is None else shift)
    x_={(0,1):arb(.5),(1,0):arb(-.5)}; S_={(0,1):arb(1)}; one={(0,0):arb(1)}; dd={(1,0):arb(1)}
    PH=pa(sc(one,p[0]),sc(S_,p[1]),sc(x_,p[2]),sc(pa(pm(S_,S_),sc(pm(x_,x_),-2)),p[3]),sc(pm(S_,x_),p[4]),sc(pm(x_,x_),p[5])); cnt=0
    for Y,r,u,T,yh in subs:
        ta=t*(1-t); c=ta*(2-t)/12; a0=t*u-r.k; l1=kp*(-4*C+2*C*T+4*C*T*(t-4*C*T+2*C*T*T)); B0=t*al-l1; L0=2*al+e1; assert a0>0
        Zs=max(abs(f_(L0)),abs(f_(L0+g*m)),abs(f_(L0-ta*2*m)),abs(f_(L0+g*m-ta*2*m)))/(2*f_(a0)); Zk=3*Zs+1; Zk=min(Zk,Z0/yh) ; ed=[Zk*i/N for i in range(N+1)]
        cu=u*ta*Y/3; bands=[[(a0,-3*cu*arb(z)**2,2*cu*arb(z)**3) for z in ((0.,) if not multi else (0.,-.5,-1.,-2.,-3.,-5.))]]      # Z<=0: -Z^3 convex, above its tangents
        for z1,z2 in zip(ed,ed[1:]): z1,z2=arb(z1),arb(z2); cu=u*ta*arb(yh)/3; bands.append([(a0,-cu*(z1*z1+z1*z2+z2*z2)-2*a0*h_,cu*z1*z2*(z1+z2)+2*a0*h_*z1) for h_ in ((0,) if not multi else (0,1,2,3,5))])     # + lam(z1-Z)<=0 on the band
        if Zk<Z0/yh: a_=a0-u*ta*arb(Z0)/3; lam=a_*arb(Zk); bands.append([(a_,-lam,lam*arb(Zk))])   # Z>=Zk, yZ<=Z0
        # Z enters as (L-u ta w-ep w^2)Z+a Z^2, w=nu^2, ep=u c(3-t)y;  g(w)=B0 w+u c w^2-(L-u ta w-ep w^2)^2/(4a)+K0, R0(nu)=g(nu^2)
        ep=u*c*(3-t)*Y; e_=arb(hi(u*c*(3-t)))*arb(V0)**2; ut=u*ta
        for ib,forms in enumerate(bands):
            WW=[]
            for a,dL,K0 in forms:
                L=pa(sc(one,L0+dL),sc(S_,g)); Lm=arb(max(hi(abs(L0+dL)),hi(abs(L0+dL+g*m)))); M_=pa(L,sc(dd,-ut),sc(pm(dd,dd),-ep))
                Cw=12*u*c-(ut+e_)*(ut+2*e_)/a-2*(ut+2*e_)**2/a; neg=max(0.,hi(-Cw)); mu=arb(lo((2*r.ca-arb(neg)*arb(V0)**2)/arb(yh)-2*(abs(B0)+Lm*(ut+2*e_)/(2*a))-4*Lm*e_/a)); assert mu>0; dbg=()
                gp=pa(sc(one,B0),sc(dd,2*u*c),sc(pm(M_,pa(sc(one,ut),sc(dd,2*ep))),1/(2*a)))       # g'(w) at w=d
                Wp=pa(sc(dd,B0),sc(pm(dd,dd),u*c),sc(pm(M_,M_),-1/(4*a)),sc(one,K0),sc(pm(dd,pm(gp,gp)),-2/mu),sc(PH,-1))
                WW.append(Wp)
            ok,why,k=polypos(WW,m,pt); cnt+=k
            if not ok: return False,('poly',yh,ib,str(why),float(sl),dbg)
    # Region II
    h,wc,rc,am=caps(m,r0.fs,V1); am=math.sqrt((m-1)*yb)*(1+1e-12); padk=float(kp.mid())**2*.3*3*wc*wc; nb=0
    for y in (ya,yb):
        r=params(m,n,kp*arb(y),c1); A=f_(2/s*(1+al*y)); eta=f_(-(2-2*r.k)+e1*y); fg=f_(g); k=r.fk; P=[f_(2/s-r.k+2/s*al*y+p[0]*y*y),f_(p[1])*y,f_(p[2])*y,f_(p[3]),f_(p[4]),f_(p[5])]; ex=(max(0,-2*f_(p[0]))+padk)*(yb-ya)**2/8+1e-13
        qf=lambda a,b,tg:[z for w in(a,b) for z in (-k*w*w+eta*(w-1),fg*(w-1))]
        for cells,vl in ((wgrid(0.,1-Z0)+(wgrid(1+Z0,wc) if wc>1+Z0 else []),0.),([(1-Z0,1+Z0,0)],V0)):
            st=boxes(r,A,P,am,m*yb*(1+1e-12),cells,qf,tl,vlo=vl,extra=ex); nb+=st.n
            if st.fail: return False,('II',y,vl,st.fail,str(st.ex))
    return True,(float(sl/float(t)),cnt,nb,round(time.time()-T0,2))
if __name__=='__main__':
    m,n=map(int,sys.argv[1:3]); sec=float(sys.argv[3]); T0=time.time(); d=json.load(open(f'{CD}loc2_{m}_{n}.json')); fo=f'{HERE}/indloc_{m}_{n}.json'; res=json.load(open(fo)) if os.path.exists(fo) else {}; c1=C1(m,n)
    for i,x in enumerate(d['done']):
        if res.get(str(i),[0])[0] or time.time()-T0>sec: continue
        
        for kw in (dict(pt=3),dict(N=300,pt=5),dict(N=300,Nsub=24,pt=20)):
            o=cell(m,n,c1,d['V1'],x,**kw)
            if o[0]: break
        res[str(i)]=[o[0],str(o[1])]; json.dump(res,open(fo,'w'))
        if '-v' in sys.argv: print(i,x[:2],o,flush=True)
    print((m,n),'small y ok',sum(z[0] for z in res.values()),'of',len(d['done']),{k:z for k,z in res.items() if not z[0]})
