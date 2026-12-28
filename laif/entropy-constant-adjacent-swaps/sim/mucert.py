# classes V in [Va,Vb], Va>1, with row multipliers.  usage: mucert.py m n V1 seconds [ratioV]
# certificate: A, W-nodes, mu (piecewise linear), w-nodes, P.  Inequality for |a|,|b|<=amax, D=a-b, S=a^2+b^2, all 0<=|v|<=w<=wcap, W_i,W_j>=w/(m-1)-1:
#  A l(w,v^2)-k w^2-t v^2+ca(v-D)^2+sum_{W in{W_i,W_j}}[K W^2+mu(W)(w-1-W)+p1 W] >= P(D,S),  K=alpha*cs
import numpy as np,sys,json,os,time,math
sys.path.insert(0,sys.path[0]); from fc import *; import verify as ve
from scipy.sparse import coo_matrix,vstack,csr_matrix
from flint import arb
def vopt(c,A,w,D):
    """argmin over 0<=v<=w of A l - t v^2 + ca (v-D)^2 (convex in v), D>=0; arrays"""
    lo_=np.zeros(np.broadcast(w,D).shape); hi_=np.broadcast_to(w,lo_.shape).astype(float).copy(); s,t=c.s,c.t
    for _ in range(45):
        v=(lo_+hi_)/2; g=A*s*((w+v)**t-(w-v)**t)/2-2*c.lm*v+2*c.ca*(v-D); lo_=np.where(g<0,v,lo_); hi_=np.where(g<0,hi_,v)
    return (lo_+hi_)/2
def optimise(c,y1,y2,NW=36,Nw=44,N=19,iters=14,gmax=3.,rho=0.,extra=()):
    m=c.m;s=c.s;t=c.t;K=(m-1)/(m-2)*c.cs; K2=rho*K; K=K-K2; L=.02*t
    w=np.unique(np.concatenate([np.linspace(0,.6,6),np.linspace(.6,1.7,23),np.linspace(1.7,min(3,c.wcap),8),np.geomspace(min(3,c.wcap),c.wcap,Nw-20)])); Nw=len(w)
    Wn=np.linspace(-1,c.rc-1,NW); Wf=np.linspace(-1,c.rc-1,3*(NW-1)+1)
    am=min(c.amax,((m-1)*y2)**.5); u=np.linspace(-1,1,N)*am; a,b=np.meshgrid(u,u); q=(a<=b)&(a+b>=-1e-12); a=a[q];b=b[q];D=b-a;S=a*a+b*b; e_=np.linspace(.06,1,36)*am; D=np.append(D,2*e_); S=np.append(S,2*e_**2*.95); D=np.append(D,[z[0] for z in extra]); S=np.append(S,[z[1] for z in extra]); co=basis(D,S); G=len(D)
    yr=max(y2,.02); sc=yr**np.array([0,1,1,2,2,2.])
    nv=1+NW+Nw+6+3+1+Nw+2; ng=nv-2; nh=nv-1; ig=1+NW+Nw+9; i1=ig+1; am2=am*am; iP=1+NW+Nw; I=[];J=[];X=[];rhs=[]; r=0     # A, mu, m_w, P, cv, u
    def add(row,h):
        nonlocal r
        for j,x in row: I.append(r);J.append(j);X.append(x)
        rhs.append(h); r+=1
    for i,x in enumerate(w):
        wl=w[i-1] if i else 0.
        for z in np.append(Wf,wl/(m-1)-1):
            if z>=wl/(m-1)-1-1e-12:
                k=min(int((z+1)/(c.rc)*(NW-1)),NW-2); f=(z-Wn[k])/(Wn[1]-Wn[0]); f=min(max(f,0),1)
                add([(1+NW+i,1),(iP+8,-z),(1+k,-(x-1-z)*(1-f)),(2+k,-(x-1-z)*f)],K*z*z); add([(i1+i,1),(ig,am2*z),(iP+8,-z),(1+k,-(x-1-z)*(1-f)),(2+k,-(x-1-z)*f)],K*z*z)
    for V in np.linspace(c.Va,c.Vb,7): add([(iP+6,1),(0,V)],V**(2/s))
    for y in (y1,(y1+y2)/2,y2):
        for e in c.erng(y): add([(iP+7,1),(iP+6,-1)]+[(nh,2*e)]+[(iP+j,-x) for j,x in enumerate(c.mom(y,e)/sc)],-c.s0+c.k)
    if rho:
        for z in np.linspace(0,1,41)**2*1.5: add([(ng,2*z),(nh,-4*K2)],z*z)
    ob=np.zeros(nv); ob[iP+7]=-1; bd=[(.2,8)]+[(-6,6)]*NW+[(None,None)]*Nw+[(-50,50)]*6+[(None,None)]*2+[(-6,6),(0,gmax)]+[(None,None)]*Nw+([(0,3.),(0,None)] if rho else [(0,0),(0,0)]); A=2/s*((c.Va+c.Vb)/2)**(2/s-1); best=None
    ww=w[None,:]; DD=D[:,None]
    for it in range(iters):
        v=vopt(c,A,ww,DD); l=((ww+v)**s+(ww-v)**s)/2; fix=-c.k*ww**2-c.lm*v*v+c.ca*(v-DD)**2
        if it: 
            sl=A*l+fix+(2-S/am2)[:,None]*x[1+NW:iP][None,:]+(S/am2)[:,None]*x[i1:i1+Nw][None,:]+(x[ig]+x[ng])*S[:,None]*(ww-1)-(co@(x[iP:iP+6]/sc))[:,None]; tru=sl.min(); val=x[iP+7]+min(tru,0)
            if best is None or val>best[0]: val-=2*c.erng(y2)[1]*max(0,(x[ng]**2/(4*K2) if rho else 0)-x[nh]); best=(val,A,x.copy()) if best is None or val>best[0] else best
            if tru>-.02*max(abs(x[iP+7]),L): break
            sel=np.argwhere(sl<np.minimum(0,np.sort(sl,1)[:,[2]]+1e-12)) 
        else: sel=np.argwhere(np.ones((G,Nw),bool))
        for g,i in sel: add([(0,-l[g,i]),(1+NW+i,-2+S[g]/am2),(i1+i,-S[g]/am2),(ig,-S[g]*(w[i]-1)),(ng,-S[g]*(w[i]-1))]+[(iP+j,co[g,j]/sc[j]) for j in range(6)],fix[g,i])
        R=linprog(ob,csr_matrix((X,(I,J)),shape=(r,nv)),rhs,bounds=bd,method='highs')
        if R.status!=0: break
        x=R.x; A=x[0]
        if x[iP+7]<.1*L: return x[iP+7]/L,None
    if best is None: return -9,None
    val,A,x=best; P=x[iP:iP+6]/sc; P=[float(z) for z in P]
    return val/L,dict(A=float(A),mu=[float(z) for z in x[1:1+NW]],w=[float(z) for z in w],P=P,rc=c.rc,p1=float(x[iP+8]),g=float(x[ig]),g2=float(x[ng]),rho=rho)
def check(r,c,cert,Va,Vb,y1,y2,em):
    """rigorous"""
    m=r.m;s=r.s;t=r.t; h,wcap,am=r.caps(c,Vb); am=min(am,math.sqrt((m-1)*y2)*(1+1e-9)); L=.02*c.t
    A=cert['A']; w=[z for z in cert['w'] if z<wcap]+[wcap]
    if len(w)>2 and w[-1]-w[-2]<1e-6*wcap: w.pop(-2)
    rc=r.rc; NW=len(cert['mu']); Wn=[-1+cert['rc']*i/(NW-1) for i in range(NW)]
    if rc>Wn[-1]+1: Wn[-1]=rc-1      # widen the last node, mu stays piecewise linear on the exact double nodes
    MU=[arb(z) for z in cert['mu']]; WN=[arb(z) for z in Wn]; K=r.al*r.cs; rho=cert.get('rho',0.); g2=arb(cert.get('g2',0.)); hq=g2*g2/(4*arb(rho)*K) if rho else arb(0); K=K*(1-arb(rho)); p1=arb(cert['p1']); g=arb(cert['g']); a2=arb(am)*arb(am)*(1+arb(2)**-40)
    def mlow(x,wl,p1):
        """lower bound of min over W in [wl/(m-1)-1, rc-1] of K W^2+mu(W)(x-1-W)"""
        out=1e9; z0=wl/(m-1)-1-1e-12; x=arb(x)
        for i in range(NW-1):
            if Wn[i+1]<z0: continue
            d=(MU[i+1]-MU[i])/(WN[i+1]-WN[i]); q2=K-d; b0=MU[i]-d*WN[i]; q1=d*(x-1)-b0+p1; q0=b0*(x-1); Q=lambda z:q0+q1*z+q2*z*z
            lw=arb(max(Wn[i],z0)); out=min(out,ve.lo(Q(lw)),ve.lo(Q(WN[i+1])))
            if not q2<=0:
                if not q2>0: er=abs(q2)*(WN[i+1]-lw)**2; out=min(out,ve.lo(Q(lw)-er),ve.lo(Q(WN[i+1])-er)); continue   # sign undecided: chord minus curvature
                zs=-q1/(2*q2)
                if not(zs<lw or zs>WN[i+1]): out=min(out,ve.lo(q0-q1*q1/(4*q2)))
        return out
    cells=[]
    for w1,w2 in zip(w,w[1:]):
        # split long cells
        n=max(1,math.ceil((w2-w1)/.35)) if w1<4 else max(1,math.ceil((w2-w1)/(.12*w1)))
        for i in range(n):
            u1=w1+(w2-w1)*i/n; u2=w1+(w2-w1)*(i+1)/n if i<n-1 else w2; U1,U2=arb(u1),arb(u2); lin=lambda h1,h2:((h2-h1)/(U2-U1),h1-(h2-h1)/(U2-U1)*U1)
            k0,k1=lin(-r.k*U1**2,-r.k*U2**2); s0,b0=lin(arb(mlow(u1,u1,p1)),arb(mlow(u2,u1,p1))); s1,b1=lin(arb(mlow(u1,u1,p1-g*a2)),arb(mlow(u2,u1,p1-g*a2)))
            cells.append((u1,u2,k0+2*s0,(s1-s0)/a2+g+g2,k1+2*b0,(b1-b0)/a2-g-g2))   # (2-S/a2) m0+(S/a2) m1+g S (w-1)-k w^2
    P=list(cert['P']); f=cellmin(r,A,cells); T,neg=ve.T_of(P,r.ca)
    # shift p0 so that half of the slack goes to each side
    RH=lambda P:ve.rhs(r,[P[0],P[1],P[2],arb(P[3])-hq,P[4],P[5]],A,0.,Va,Vb,y1,y2,em)   # hq: E(phi_i^4+phi_j^4) g2^2/(4 rho K)
    q=RH(P); P[0]-=.95*q; cert['Pv']=list(P); T,neg=ve.T_of(P,r.ca); q=RH(P)
    if q<0: return False,('rhs',q/L)
    n,fl=ve.quad(f,T,neg,am,20000,2); return fl is None,(round(q/L,3),n,fl)
def theta(r,c,Va,Vb,y1,y2,em):
    """second kind of certificate (psi=g phi^2+theta alpha W), all-chord check"""
    import cp
    h,w,am=r.caps(c,Vb); c.amax=am; am=min(am,math.sqrt((r.m-1)*y2)*(1+1e-9)); ys=[y1,(y1+y2)/2,y2]; best=-9
    for th in (0.,.03,.06,.1):
        q=cp.optimise(c,ys,th,25,12,good=1.); best=max(best,q[0])
        if q[1] is None or q[0]<.1: continue
        A,eta,g,th,p1=map(float,q[1]); val,P=fc_solve(c,ys,A,eta,g,41,None,None,th,p1)
        if P is None or val<.05: continue
        L=.02*c.t; P=[float(z) for z in P]; P[0]-=.65*val*L; T,neg=ve.T_of(P,r.ca); q=ve.rhs(r,P,A,g,Va,Vb,y1,y2,em)
        if q<0: continue
        n,f=ve.quad(ve.tailf(r,A,eta,g,0.,w,.15,th,p1),T,neg,am,20000,2)
        if f is None: return True,(q/L,n),dict(kind='theta',par=[A,eta,g,th,p1],P=P)
    return False,best,None
fc_solve=solve
def cellmin(r,A,cells):
    """min over the cells of A l + (sl w + c0) + (ca-t)v^2 - 2 ca D v, convex; returns function (D,S)"""
    s,t=r.s,r.t; h=arb(A)/2; e=s/t; co=h*t; ka=-r.ka; fka=-r.fka; assert ka>=0
    opt=ve.optf(r,A)
    def val(D,S):
        out=1e9; D_=arb(D)
        for w1,w2,sa,sb,ca_,cb in cells:
            sl=sa+sb*arb(S); c0=ca_+cb*arb(S); fs=float(sl.mid())
            wm,v,dn=opt(w1,D,fs)
            if dn<0:
                wm,v,dp=opt(w2,D,fs)
                if dp>0:
                    l_,u_=w1,w2
                    for _ in range(18):
                        wm=(l_+u_)/2; wm,v,d_=opt(wm,D,fs)
                        if d_>0: u_=wm
                        else: l_=wm
            V=arb(v); nu=fs+2*fka*v-2*r.fca*D+A*r.fs*(wm+v)**r.ft; N=arb(nu); tot=c0-ka*V*V+N*(arb(w1) if nu>0 else arb(w2)); sl2=sl-N; vs=2*ka*V-2*r.ca*D_
            for sg in (1,-1):
                x=-(sl2+sg*vs)/2/(h*s)
                if ve.hi(x)>0: x=arb(ve.hi(x)); tot-=co*x**e
            out=min(out,ve.lo(tot))
        return arb(out)
    return val
if __name__=="__main__":
    m,n=map(int,sys.argv[1:3]); V1=float(sys.argv[3]); sec=float(sys.argv[4]); gr=float(sys.argv[5]) if len(sys.argv)>5 else 1.6; T0=time.time()
    c=C(m,n); r=ve.R(m,n); em=ve.emin(m); sv=[a[2:] for a in sys.argv if a.startswith('S=')]; fn=f"{sys.path[0]}/mu{'s' if sv else ''}_{m}_{n}.json"; st=json.load(open(fn)) if os.path.exists(fn) else None
    if st and 'retry' in sys.argv: st['todo']=[z[:4]+[6] for z in st['fail']]+st['todo']; st['fail']=[]
    if st is None:
        Vm=float(sv[0]) if sv else ve.hi(arb(m*(m-1))**r.t); td=[]; Vs=[V1]
        while Vs[-1]<Vm: Vs.append(min(Vm,1+(Vs[-1]-1)*gr))
        for a,b in zip(Vs,Vs[1:]):
            c.setV(a,min(b,c.Vmax)); r.caps(c,b); ym=min(c.amax**2,c.amax*(m-1)/m)*(1+1e-9); ys=[0,.002] if sv else [0,.05]; ym=.002 if sv else ym
            while ys[-1]<ym: ys.append(min(ym,ys[-1]*1.8))
            td+=[[a,b,y,z,0] for y,z in zip(ys,ys[1:])]
        st=dict(V1=V1,todo=td,done=[],fail=[])
    while st['todo'] and time.time()-T0<sec:
        a,b,y,z,dep=st['todo'].pop(0); c.setV(a,min(b,c.Vmax)); import maj; tau=maj.tau_of(m,n,a,y,z); c.setK(tau); r.setK(arb(tau)); ok=False; info=[]; v=-9.; ve.SM[0]=m*z; import rowcert
        RO='rowonly' in sys.argv
        for rho in ((.5,) if RO else (.5,.8,.25)):       # Kind 3 first
            ex=[]
            for _ in range(5 if RO else 3):
                v_,ct=rowcert.optimise(c,y,z,rho=rho,extra=ex); v=max(v,v_)
                if ct is None: break
                ok,i1=rowcert.check(r,c,ct,a,b,y,z,em)
                if ok or v_<.05 or i1[0]=='rhs': break
                f_=i1[2]; ex+=[(f_[0],f_[1]),(f_[0]*.94,f_[1]*.94**2),(f_[0]*1.06,f_[1]*1.06**2)]
            if ct is not None: info.append(('row',rho,i1))
            if ok or v<-1: break
        for rho in () if ok or 'rowonly' in sys.argv else ((0.,.4,.75) if y<.05 else (.75,.4,0.)):
            ex=[]
            for _ in range(3):          # failing nodes are fed back into the LP grid
                v_,ct=optimise(c,y,z,rho=rho,extra=ex); v=max(v,v_)
                if ct is None: break
                ok,i1=check(r,c,ct,a,b,y,z,em)
                if ok or v_<.05 or i1[0]=='rhs': break
                f_=i1[2]; ex+=[(f_[0],f_[1])]+[(f_[0]*q,f_[1]*q*q) for q in (.93,1.07) if f_[1]*q*q<=2*min(c.amax**2,(m-1)*z)]
            if ct is None: continue
            info.append((rho,len(ex),i1))
            if ok or v_<.1: break
        if not ok and not RO: ok,i2,ct=theta(r,c,a,b,y,z,em); info=(info,i2)
        if '-v' in sys.argv or not ok: print('%.4f %.4f y %.3f %.3f dep %d val/L %.2f'%(a,b,y,z,dep,v),ok,info,'%.1f'%(time.time()-T0),flush=True)
        if ok: st['done'].append(dict(cell=[a,b,y,z],val=v,cert=ct))
        elif dep<(9 if RO else 7): st['todo'][:0]=[[a,(a+b)/2,y,z,dep+1],[(a+b)/2,b,y,z,dep+1]] if dep%2==0 else [[a,b,y,(y+z)/2,dep+1],[a,b,(y+z)/2,z,dep+1]]
        else: st['fail'].append([a,b,y,z,v])
        json.dump(st,open(fn,'w'))
    print('todo',len(st['todo']),'verified',len(st['done']),'fail',st['fail'])
