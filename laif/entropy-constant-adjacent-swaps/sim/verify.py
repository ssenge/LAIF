# rigorous (arb ball arithmetic) verification of certificates from cover.py. usage: verify.py m n seconds
import sys,json,os,time,math,numpy as np
from flint import arb,ctx
sys.path.insert(0,sys.path[0]); import fc
ctx.prec=80
def num(z):
    z=float(z)
    if z!=z: raise ArithmeticError('undefined ball')   # min/max would drop a NaN silently
    return z
lo=lambda x: math.nextafter(num(x.lower()),-math.inf)
hi=lambda x: math.nextafter(num(x.upper()),math.inf)
class R:
    def __init__(s,m,n,raw=False):
        s.m=m;s.n=n; x=arb.pi()/(2*n); p=((m-1)*x).sin()/(((m-1)*x).sin()-((m-3)*x).sin()); t=s.t=1/(2*p-1); s.s=1+t
        if raw: return
        import maj; s.al=arb(m-1)/(m-2); s.c1=arb(maj.c1(m,n)); s.setK(arb(0))
    def setK(s,tau):
        import maj; m,t=s.m,s.t; s.tau=tau; s.k,s.ka,s.lam,s.lm,s.s0=maj.weights(m,t,s.c1,tau); s.A2=(s.k+s.ka)/2; s.B2=(s.k-s.ka)/2
        s.cs=s.k-s.lam; s.ca=s.lm-s.ka; assert s.A2>0 and s.cs>0 and s.ca>0
        s.fka_=-float(s.ka.mid()); s.ft,s.fA2,s.fB2,s.fk,s.fka,s.fca,s.fs=[float(z.mid()) for z in(t,s.A2,s.B2,s.k,s.ka,s.ca,s.s)]
    # ---- caps
    def caps(r,c,Vb):
        m=r.m; s=r.s; N=m*(m-1); M=arb(N)/2; Vb=arb(Vb)
        def ok(h,N): h=arb(h); return ((h**s+(N-1)*((N-h)/(N-1))**s)/N)>=Vb
        h=c.hcap*(1+1e-7); h=h if h<N and ok(h,arb(N)) else float(N)
        w=c.wcap*(1+1e-7); w=w if w<N/2 and ok(w,M) else N/2
        a=c.amax; top=(m-1)/2
        if a<top:
            d=2*m*arb(a)/(m-1); rm=(m-float(d.mid()))/(m-2); g=lambda q:((m-(m-2)*q+d)/2)**s+arb.max((m-(m-2)*q-d)/2,arb(0))**s+(m-2)*q**s
            fd=float(d.mid()); f=lambda q:((m-(m-2)*q+fd)/2)**r.fs+max((m-(m-2)*q-fd)/2,0)**r.fs+(m-2)*q**r.fs
            l,u=0.,rm
            for _ in range(200):
                x1=l+(u-l)*.382;x2=l+(u-l)*.618
                if f(x1)<f(x2): u=x2
                else: l=x1
            q=arb((l+u)/2)*(1-arb(2)**-40); dg=s*(m-2)*(q**r.t-(((m-(m-2)*q+d)/2)**r.t+((m-(m-2)*q-d)/2)**r.t)/2)
            rmu=(m-d)/(m-2); low=arb.min(g(q)-dg*q,g(q)+dg*(rmu-q))-arb(2)**-60     # convex on [0,rmu]: tangent at q, evaluated at both ends
            if not low/m>=Vb: a=top
        else: a=top
        q=arb(c.rc); r.rc=c.rc if c.rc<m/2 and (2*q**s+(m-2)*((m-2*q)/(m-2))**s)/m>=Vb else m/2; c.rc=r.rc
        return h,w,a
def T_of(P,ca):
    P=[arb(z) for z in P]; p0,p2,p11,p4,p31,p22=P
    def T(D,S): x=(S-D*D)/2; return p0+p2*S+p11*x+p4*(S*S-2*x*x)+p31*S*x+p22*x*x-ca*D*D
    q=p22-2*p4
    def neg(D1,D2,S1,S2):
        """upper bounds of -T_DD, -T_SS on the cell"""
        b=[]
        for S in (S1,S2):
            for DD in (D1*D1,D2*D2): b.append(hi(-(-p11+q*(3*arb(DD)-arb(S))-p31*arb(S)-2*ca)))   # affine in (D^2,S)
        return max(0,max(b)),max(0,hi(-(2*p4+q/2+p31)))
    return T,neg
def core(r,A,eta,g,wc,h_max):
    """returns function (D,S)-> rigorous lower bound of min_{w<=wc} [f - ca D^2]"""
    t=r.t;s=r.s;Aa=arb(A);et=arb(eta);ga=arb(g);hf=min(2*wc,h_max);hm=arb(hf);hms=hm**s; fs,ft=r.fs,r.ft; al=A/2
    be=al*fs*ft; A2,B2,ca=r.fA2,r.fB2,r.fca
    st={}
    def val(D,S):
        z=eta+g*S; tp=z/2-ca*D; tm=z/2+ca*D
        x,y=1+min(D,.9),max(1-D,.02); best=None
        for it in range(60):
            xt=x**ft; yt=y**ft; gx=al*fs*xt-A2*x-B2*y+tp; gy=al*fs*yt-A2*y-B2*x+tm
            hx=be*xt/x-A2; hy=be*yt/y-A2; det=hx*hy-B2*B2
            if hx>0 and det>0: sx=-(hy*gx+B2*gy)/det; sy=-(hx*gy+B2*gx)/det
            else: sx=-gx*x*2; sy=-gy*y*2
            nx=min(max(x+sx,x/4),2*x+.1); ny=min(max(y+sy,y/4),2*y+.1)
            if abs(nx-x)+abs(ny-y)<1e-15*(x+y): x,y=nx,ny; break
            x,y=nx,ny
        x=min(x,hf*.999); y=min(y,hf*.999)
        # H H' = xy + y(H-x) + x(H'-y) + dd',  dd' <= (om d^2 + d'^2/om)/2 for every om>0
        bx=(al*(hf**fs-x**fs-fs*x**ft*(hf-x))*2/(hf-x)**2-A2)/B2; by=(al*(hf**fs-y**fs-fs*y**ft*(hf-y))*2/(hf-y)**2-A2)/B2
        ox=min(bx,(be*x**(ft-1)-A2)/B2); oy=min(by,(be*y**(ft-1)-A2)/B2)
        if not(ox>0 and oy>0): st['bad']=st.get('bad',0)+1; return arb(-1e9)
        if ox*oy<1: st['tight']=st.get('tight',0)+1
        om=arb(math.sqrt(ox/oy)); X=arb(x);Y=arb(y); Xs=X**s; Ys=Y**s; ze=et+ga*arb(S); h=Aa/2; B=r.B2
        if not (h*s*t*Xs/X/X-r.A2-B*om>=0 and h*s*t*Ys/Y/Y-r.A2-B/om>=0): st['bad']=st.get('bad',0)+1; return arb(-1e9)
        TP=ze/2-r.ca*arb(D)-B*Y; TM=ze/2+r.ca*arb(D)-B*X
        u=h*Xs-r.A2*X*X/2+TP*X; du=h*s*Xs/X-r.A2*X+TP; w=h*Ys-r.A2*Y*Y/2+TM*Y; dw=h*s*Ys/Y-r.A2*Y+TM
        ue=h*hms-r.A2*hm*hm/2-B*om*(hm-X)**2/2+TP*hm; we=h*hms-r.A2*hm*hm/2-B/om*(hm-Y)**2/2+TM*hm
        L=min(lo(u-abs(du)*hm),lo(ue))+min(lo(w-abs(dw)*hm),lo(we))
        return arb(L)+B*X*Y-ze
    val.st=st
    return val
def optf(r,A):
    r.fka_=-r.fka
    def opt(w,D,fsl):
        v=min(D,w)*.9
        for _ in range(40):
            a=(w+v)**r.ft; b=max(w-v,1e-13)**r.ft; gv=A/2*r.fs*(a-b)+2*r.fka_*v-2*r.fca*D
            hv=A/2*r.fs*r.ft*(a/(w+v+1e-13)+b/max(w-v,1e-13))+2*r.fka_; nv=min(max(v-gv/hv,0),w)
            if nv==w and v<w*(1-1e-9): nv=(v+w)/2
            if abs(nv-v)<1e-13: v=nv; break
            v=nv
        a=(w+v)**r.ft; b=max(w-v,0)**r.ft; gv=A/2*r.fs*(a-b)+2*r.fka_*v-2*r.fca*D
        return w,v,A/2*r.fs*(a+b)+fsl+(gv if v>w*(1-1e-6) else 0)
    return opt
def tailf(r,A,eta,g,wc,wcap,dw,th=0.,p1=0.):
    if th==0 and p1==0: return tail1(r,A,(r.k,arb(eta),arb(g),-arb(eta),-arb(g)),wc,wcap,dw)
    fs=[tail1(r,A,b,wc,wcap,dw) for b in fc.branches(r,arb(A),arb(eta),arb(g),arb(th),arb(p1))]
    return lambda D,S: arb(min(lo(f(D,S)) for f in fs))
def tail1(r,A,br,wc,wcap,dw):
    """min over wc<=w<=wcap of f - ca D^2, chord for -k w^2 on cells"""
    if wc>=wcap: return None
    t=r.t;s=r.s;h=arb(A)/2; K,L0,L1,C0,C1=br; fK,fL0,fL1=[float(z.mid()) for z in (K,L0,L1)]; assert K>0 or K<0; ws=[wc]
    while ws[-1]<wcap: ws.append(min(wcap,ws[-1]+max(dw,.12*ws[-1])))
   
    e=s/t; co=h*t; ka=-r.ka; assert ka>=0
    opt=optf(r,A)
    def val(D,S):
        ze=L0+L1*arb(S); cc=C0+C1*arb(S); D_=arb(D); out=1e9
        for w1,w2 in zip(ws,ws[1:]):
            W1,W2=arb(w1),arb(w2); fsl=-fK*(w1+w2)+fL0+fL1*S
            # float: minimiser (wm,v) of the convexified function on the cell
            wm,v,dn=opt(w1,D,fsl)
            if dn<0:
                wm,v,dp=opt(w2,D,fsl)
                if dp>0:
                    l_,u_=w1,w2
                    for _ in range(18):
                        wm=(l_+u_)/2; wm,v,d_=opt(wm,D,fsl)
                        if d_>0: u_=wm
                        else: l_=wm
            V=arb(v); sl=-K*(W1+W2)+ze; cst=(K*W1*W2 if fK>0 else K*((W1+W2)/2)**2)+cc-ka*V*V   # K>0: chord of -K w^2 on the cell; K<0: tangent at the midpoint
            # multiplier: + nu (w1-w), nu>=0, or + nu (w2-w), nu<=0; both are <= 0 on the cell
            nu=fsl+2*r.fka_*v-2*r.fca*D+A*r.fs*(wm+v)**r.ft; N=arb(nu); sl2=sl-N; cst2=cst+N*(W1 if nu>0 else W2)
            vs=2*ka*V-2*r.ca*D_
            tot=cst2
            for sg in (1,-1):
                th=(sl2+sg*vs)/2         # min_H h H^s + th H
                x=-th/(h*s)
                if hi(x)>0: x=arb(hi(x)); tot-=co*x**e
            out=min(out,lo(tot))
        return arb(out)
    return val
SM=[math.inf]   # bound S<=m*y2 of the current cell
def quad(valf,T,neg,am,budget,n0=8,maxd=14):
    """check valf(D,S)>=T(D,S) on the domain by bilinear interpolation of a concave function. returns (#nodes, first failure)"""
    cache={}; X=2*am; Y=2*am*am; F=1<<maxd
    def node(i,j):
        if (i,j) not in cache:
            D=X*(i/F)/n0; S=Y*(j/F)/n0; cache[i,j]=lo(valf(D,S)-T(arb(D),arb(S)))
            if len(cache)>budget: raise RuntimeError('budget')
        return cache[i,j]
    st=[(i*F,j*F,F) for i in range(n0) for j in range(n0)]; mind=F
    try:
        while st:
            i,j,h=st.pop(); D1,D2,S1,S2=X*(i/F)/n0,X*((i+h)/F)/n0,Y*(j/F)/n0,Y*((j+h)/F)/n0
            if S2*(1+1e-9)<D1*D1/2 or S1>SM[0]*(1+1e-9): continue
            u=2*S1-D2*D2
            if (math.sqrt(max(u,0))+D1)/2>am*(1+1e-9): continue
            a,b=neg(D1,D2,S1,S2); err=((D2-D1)**2*a+(S2-S1)**2*b)/8*(1+1e-9)
            if err<1e9 and min(node(i,j),node(i+h,j),node(i,j+h),node(i+h,j+h))>=err: continue
            if h==1 : return len(cache),(D1,S1,node(i,j),err)
            # a corner clearly inside the domain and negative => fail at once
            for (p,q) in ((i,j),(i+h,j),(i,j+h),(i+h,j+h)):
                D=X*(p/F)/n0;S=Y*(q/F)/n0
                if D*D/2<=S<=SM[0] and (math.sqrt(2*S-D*D)+D)/2<=am and node(p,q)<0: return len(cache),(D,S,node(p,q),'neg')
            h//=2; mind=min(mind,h); st+=[(i,j,h),(i+h,j,h),(i,j+h,h),(i+h,j+h,h)]
    except RuntimeError: return len(cache),(D1,S1,node(i,j),'budget')
    return len(cache),None
def rhs(r,P,A,g,Va,Vb,y1,y2,evenbound):
    """rigorous: cV-1+k+E P - tail >=0 for y in [y1,y2], both ends of e"""
    m=r.m; s=r.s; A=arb(A); P=[arb(z) for z in P]; g=arb(g); Vs=(A*s/2)**(s/(2-s)); cV=lo(Vs**(2/s)-A*Vs)
    if Vs<Va: cV=max(cV,lo(arb(Va)**(2/s)-A*arb(Va)))
    if Vs>Vb: cV=max(cV,lo(arb(Vb)**(2/s)-A*arb(Vb)))
    q=r.cs*(g/(2*r.cs))**2; worst=1e9
    for c in (evenbound,arb(m*m-3*m+3)/(m-1)):
        q2=2*P[3]*c-2*P[4]*c/(m-1)+P[5]*(m-c)/(m-1)-q*(2*c+2*(m-c)/(m-1)-4); q1=2*P[1]-P[2]/(m-1); q0=P[0]+arb(cV)-r.s0+r.k
        # quadratic on [y1,y2]: Bernstein coefficients
        a,b=arb(y1),arb(y2); B=[q0+q1*a+q2*a*a,q0+q1*(a+b)/2+q2*a*b,q0+q1*b+q2*b*b]; worst=min(worst,*(lo(z) for z in B))
    return worst
def emin(m):
    """min of m*sum phi^4/(sum phi^2)^2 over sum phi=0: critical points take <=3 values with r1+r2+r3=0"""
    if m%2==0: return arb(1)
    from fractions import Fraction as Fr
    best=None
    for k1 in range(1,m):
        for k2 in range(1,m-k1+1):
            k3=m-k1-k2
            if k3==0: v=(Fr(k2),Fr(-k1),Fr(0))
            else:
                a,b=k1-k3,k2-k3           # a r1 + b r2 = 0
                if a==0 and b==0: v=None  # all equal multiplicities: e/y^2 = 3/2 for r1+r2+r3=0
                else: v=(Fr(b),Fr(-a),Fr(a-b))
            if v is None: q=Fr(3,2)
            else:
                k=(k1,k2,k3); s2=sum(i*x*x for i,x in zip(k,v)); 
                if s2==0: continue
                q=m*sum(i*x**4 for i,x in zip(k,v))/s2**2
            best=q if best is None else min(best,q)
    return arb(best.numerator)/best.denominator
if __name__=="__main__":
    m,n=map(int,sys.argv[1:3]); sec=float(sys.argv[3]); T0=time.time(); r=R(m,n); c=fc.C(m,n); em=emin(m)
    st=json.load(open(f'{sys.path[0]}/cov_{m}_{n}.json')); fo=f'{sys.path[0]}/ver_{m}_{n}.json'; ver=json.load(open(fo)) if os.path.exists(fo) else []
    ver=[v for v in ver if v['ok']]; have={tuple(v['cell']) for v in ver}; bud=int(sys.argv[4]) if len(sys.argv)>4 else 30000
    for it in st['done']:
        cell=tuple(it[:4])
        if cell in have or time.time()-T0>sec: continue
        a,b,y,z,v,A,eta,g=it[:8]; th,p1=(it[8:]+[0.,0.])[:2]; c.setV(a,b); import maj; tau=maj.tau_of(m,n,a,y,z); c.setK(tau); r.setK(arb(tau)); SM[0]=m*z; h,w,am=r.caps(c,b); c.amax=am; am=min(am,math.sqrt((m-1)*z)*(1+1e-9))
        ysn=[y,(y+z)/2 if a>1 else (y*z)**.5,z]; log=[]; ok=False
        for att in (0,1):
            if att==0: val,P=fc.solve(c,ysn,A,eta,g,61,None,None,th,p1)
            else:
                if a==1 and y<.03: break
                tf=tailf(r,A,eta,g,0.,w,.1,th,p1); val,P=fc.solve(c,ysn,A,eta,g,33,None,lambda d,q:float(tf(d,q)),th,p1)
            if P is None: break
            yr=max(ysn[1],1e-3); L=(.02 if a>1 else yr**2)*c.t; P=[float(q) for q in P]; P[0]-=.6*val*L
            T,neg=T_of(P,r.ca); t1=time.time(); q=rhs(r,P,A,g,a,b,y,z,em)
            for mult in ((1.35,1.15,1.7,0,-1) if a==1 else (1.35,-1) if th==0 else (-1,)):
                if q<0: break
                if mult>0:
                    wc=min(w,max(1.5,mult*(1+am*am))); cf=core(r,A,eta,g,wc,h); n1,f1=quad(cf,T,neg,am,bud); 
                    if f1 is None:
                        tf=tailf(r,A,eta,g,wc,w,.3); n2,f2=quad(tf,T,neg,am,20000,2) if tf else (0,None)
                    else: n2,f2=0,'-'
                else: wc=0.; n1,f1=0,None; tf=tailf(r,A,eta,g,wc,w,.2 if mult==0 else .1,th,p1); n2,f2=quad(tf,T,neg,am,20000,2)
                ok=f1 is None and f2 is None; log.append((mult,n1,f1,n2,f2))
                if ok: break
            if ok: break
        ver.append(dict(cell=cell,ok=ok,par=[A,eta,g,th,p1,wc],P=P,am=am,mode=mult,n=[n1,n2] if q>=0 else 0))
        if not ok or '-v' in sys.argv: print('%.4f %.4f y %.4f %.4f val %.3f rhs/L %.3f'%(a,b,y,z,val,q/L),log,'%.1fs'%(time.time()-t1),flush=True)
        json.dump(ver,open(fo,'w'))
    print('verified',sum(v['ok'] for v in ver),'of',len(st['done']))
