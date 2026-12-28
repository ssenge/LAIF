"""Independent verifier for the certificates of PROOF.md, written from its text (nothing is imported from the programs in the folder above).
Method: product branch and bound over boxes (D,S,w).  For fixed (w,v) the left side minus c_a D^2 is affine in (D,S), so min_{w in cell,v} is concave in (D,S):
4 corner bounds >= T + interpolation error.  Corner bound: C(w,v)=A l - ka v^2 - 2 c_a v D is jointly convex: tangent plane at (w0,v0), v0 = argmin C(w0,.); the rest Q(w) is concave (or corrected).
Doubles with a pad 1e-12*(sum of absolute terms); (4.2) and small-y coefficients in arb.  usage: ind.py m n seconds [filter]"""
import sys,json,math,os,time,numpy as np
from flint import arb,ctx
ctx.prec=120
HERE=os.path.dirname(os.path.abspath(__file__)); CD=os.path.dirname(HERE)+'/'
f_=lambda z: float(z.mid())
def lo(z): return math.nextafter(float(z.lower()),-math.inf)
def hi(z): return math.nextafter(float(z.upper()),math.inf)
class Par: pass
def params(m,n,tau,c1):
    """arb parameters of K_tau from Section 2"""
    r=Par(); r.m,r.n=m,n; x=arb.pi()/(2*n); a=((m-1)*x).sin(); b=((m-3)*x).sin(); p=a/(a-b); t=1/(2*p-1); s=1+t; tau=arb(tau); c=arb(c1)
    d=t/2-2*c*tau+c*tau**2; e=(1-t)/2+2*c*tau+c*tau**2; assert d>=0 and p>1 and t>0 and t<arb(.5)
    q0=4*d*d; b0=8*d*e; o0=4*e*e; M=arb(m)
    r.t,r.s=t,s; r.s0=q0+b0+o0; r.lam=q0+b0*(arb(1)/2-1/(M-2))-2*o0/(M-2); r.lm=q0+b0/2; r.k=q0-b0/(M-2)+2*o0/((M-2)*(M-3)); r.ka=q0-b0/(M-2)
    r.cs=r.k-r.lam; r.ca=r.lm-r.ka; r.al=(M-1)/(M-2); assert r.cs>0 and r.ca>0 and r.ka<=0 and r.k>0
    for z in('t','s','k','ka','ca','cs','lm','al'): setattr(r,'f'+z,f_(getattr(r,z)))
    return r
def emin(m):
    if m%2==0: return arb(1)
    return arb(m*m+3)/(m*m-1)         # proved minimum for odd m, compared with a full critical point scan in lemmas.py
def caps(m,s,Vb):
    N=m*(m-1); 
    def inv(F,top):       # smallest h in [1,top] with F(h)>Vb+margin
        if F(top)<=Vb+1e-12: return float(top)
        l,u=1.,float(top)
        for _ in range(200):
            c=(l+u)/2
            if F(c)>Vb+1e-12: u=c
            else: l=c
        return u
    h=inv(lambda h:(h**s+(N-1)*((N-h)/(N-1))**s)/N,N); M=N/2; w=inv(lambda h:(h**s+(M-1)*((M-h)/(M-1))**s)/M,M)
    rc=inv(lambda q:(2*q**s+(m-2)*max((m-2*q)/(m-2),0)**s)/m,m/2)
    def G(a):
        d=2*m*a/(m-1); l,u=0.,(m-d)/(m-2); g=lambda q:(max((m-(m-2)*q+d)/2,0)**s+max((m-(m-2)*q-d)/2,0)**s+(m-2)*q**s)/m
        for _ in range(100):
            x,y=l+(u-l)*.4,l+(u-l)*.6
            if g(x)<g(y): u=y
            else: l=x
        return g((l+u)/2)
    top=(m-1)/2
    if G(top*(1-1e-12))<=Vb+1e-10: am=top
    else:
        l,u=0.,top
        for _ in range(100):
            c=(l+u)/2
            if G(c)>Vb+1e-10: u=c
            else: l=c
        am=u
    return h,w,rc,am
def lhs42(r,P,A,Va,Vb,y1,y2,g=0.,hq=arb(0),r0=0.):
    """min over the cell of cV-s0+k+E P-... (arb)"""
    m,s=r.m,r.s; A=arb(A); g=arb(g); P=[arb(z) for z in P]; VV=(A*s/2)**(s/(2-s)); h=lambda V:V**(2/s)-A*V; Va,Vb=arb(Va),arb(Vb)
    cV=h(Va) if VV<Va else h(Vb) if VV>Vb else h(VV); out=math.inf; N=24
    for em in (emin(m),arb(m*m-3*m+3)/(m-1)):
        c2=2*P[3]*em-2*P[4]*em/(m-1)+P[5]*(m-em)/(m-1)-g*g/(4*r.cs)*(2*em+2*(m-em)/(m-1)-4)-2*em*hq; c1=2*P[1]-P[2]/(m-1); c0=P[0]+cV-r.s0+r.k+arb(r0)
        ys=[arb(y1),arb(y2)]; val=[c0+c1*y+c2*y*y for y in ys]     # quadratic in y: ends, and the vertex value if convex
        out=min(out,*(lo(v) for v in val))
        if not c2<=0:
            z=-c1/(2*c2) if c2>0 else None
            if z is None or not(z<ys[0] or z>ys[1]): out=min(out,lo(c0-c1*c1/(4*c2)) if c2>0 else -math.inf)
    return out
# ---------------------------------------------------------------- the box machine
class Stat: pass
def boxes(r,A,P,am,Smax,cells,qfun,tlimit,vlo=0.,extra=0.,smooth=False,chunk=6000,maxit=10**9):
    """checks C(w,v;D)+Q(w,S) >= P(D,S)-c_a D^2+extra on 0<=D<=2am, S<=Smax, domain of (D,S), w in the cells, vlo<=|v|<=w.
    cells: list of (w1,w2,tag).  qfun(w1,w2,tag)-> (q0a,q1a,q0b,q1b): lower bounds: on the cell Q(w,S)>= the linear interpolation between q0a+q1a S at w1 and q0b+q1b S at w2 (Q concave), or already corrected."""
    t,s,ka,ca=r.ft,r.fs,r.fka,r.fca; p0,p2,p11,p4,p31,p22=[float(z) for z in P]; q=p22-2*p4; T0=time.time(); st=Stat(); st.n=0; st.fail=None; st.minw=1.
    def T(D,S): x=(S-D*D)/2; return p0+p2*S+p11*x+p4*(S*S-2*x*x)+p31*S*x+p22*x*x-ca*D*D
    ab=abs(p0)+A+4*abs(p4)*Smax**2+abs(p31)*Smax**2+abs(p22)*Smax**2+(abs(p2)+abs(p11))*Smax+ca*4*am*am
    c=np.array([x[:2] for x in cells],float); tg=np.array([x[2] for x in cells]); Q=np.column_stack(qfun(c[:,0],c[:,1],tg)); n=len(c); Dm=2*am; Sm=min(2*am*am,Smax)
    X=np.column_stack([np.zeros(n),np.full(n,Dm),np.zeros(n),np.full(n,Sm),c,Q]); stack=[(X,tg)]
    neg2=max(0.,-(2*p4+q/2+p31))+1e-13*ab
    while stack:
        X,tg=stack.pop()
        if len(X)>chunk: stack.append((X[:-chunk],tg[:-chunk])); X=X[-chunk:]; tg=tg[-chunk:]
        if time.time()-T0>tlimit: st.fail='time'; st.left=sum(len(z[0]) for z in stack)+len(X); st.ex=X[0,:6].tolist(); return st
        D1,D2,S1,S2,w1,w2=X[:,:6].T
        keep=(S2*(1+1e-9)>=D1*D1/2)&((np.sqrt(np.maximum(2*S1-D2*D2,0))+D1)/2<=am*(1+1e-9)); X=X[keep]; tg=tg[keep]
        if not len(X): continue
        st.n+=len(X); D1,D2,S1,S2,w1,w2,qa0,qa1,qb0,qb1=X.T; w0=(w1+w2)/2; h=w2-w1; w0_=w0[:,None]
        D=np.stack([D1,D2,D1,D2],1); S=np.stack([S1,S1,S2,S2],1)
        # argmin in v over [vlo,w0]
        wt=w0_**t; full=A*s/2*(2*w0_)**t-2*ka*w0_-2*ca*D       # slope at v=w0
        v=np.minimum(2*ca*D/(A*s*t*wt/w0_-2*ka),w0_*.98); g=None
        for it in range(60):
            a_=(w0_+v)**t; b_=(w0_-v)**t; g=A*s/2*(a_-b_)-2*ka*v-2*ca*D; act=(np.abs(g)>1e-14)&(full>0)&(v<w0_*(1-1e-9))
            if not act.any(): break
            hh=A*s*t/2*(a_/(w0_+v)+b_/(w0_-v))-2*ka; nv=v-g/hh; nv=np.where(nv>=w0_,(v+w0_)/2,np.maximum(nv,0)); v=np.where(act,nv,v)
        edge=(full<=0)|(v>=w0_*(1-1e-9)); v=np.where(edge,w0_,v); v=np.maximum(v,min(vlo,1e9)) if vlo else v; assert (v<=w0_).all()
        a_=(w0_+v)**t; b_=(w0_-v)**t; Cv=A*s/2*(a_-b_)-2*ka*v-2*ca*D; Cw=A*s/2*(a_+b_); C0=A/2*(a_*(w0_+v)+b_*(w0_-v))-ka*v*v-2*ca*v*D
        # tangent plane: C>=C0+Cw(w-w0)+Cv(v'-v), v' in [vlo,w] (v'<0 is worse for the opponent since D>=0)
        # edge (v=w0): v'=w-h', h'>=0, tangent for all but A/2 h'^s: C>=C0+(Cw+Cv)(w-w0)+min_h'(A/2 h'^s-Cv h').   vlo active: Cv>=0, v'>=v.   interior: |Cv| tiny
        isl=(v<=vlo)&(Cv>=0) if vlo else np.zeros_like(edge); 
        sl=np.where(edge,Cw+Cv,Cw); res=np.where(edge,A/2*t*(np.maximum(Cv,0)/(A/2*s))**(s/t)*(1+1e-9),np.where(isl,0,np.abs(Cv)*w2[:,None]*1.01))
        hh=h[:,None]/2; La=C0-sl*hh+qa0[:,None]+qa1[:,None]*S; Lb=C0+sl*hh+qb0[:,None]+qb1[:,None]*S
        pad=1e-12*(ab+np.abs(C0)+np.abs(sl)*w2[:,None]+np.abs(qa0[:,None])+np.abs(qb0[:,None])+(np.abs(qa1)+np.abs(qb1))[:,None]*S)*.1
        low=np.minimum(La,Lb)-res-pad-T(D,S)-extra; mn=low.min(1)
        b=np.max([-(-p11+q*(3*dd*dd-ss)-p31*ss-2*ca) for dd in(D1,D2) for ss in(S1,S2)],0); eD=(D2-D1)**2*np.maximum(b,0)/8*(1+1e-9); eS=(S2-S1)**2*neg2/8*(1+1e-9)
        bad=~(mn>=eD+eS)
        if not bad.any(): continue
        X=X[bad]; tg=tg[bad]; mn=mn[bad]; eD=eD[bad]; eS=eS[bad]; low=low[bad]; D=D[bad]; S=S[bad]
        # honest violation at an admissible corner: value at w0 itself, Q by the interpolation at the midpoint
        val=(C0+(qa0+qb0)[:,None]/2+(qa1+qb1)[:,None]/2*np.stack([S1,S1,S2,S2],1))[bad]-T(D,S)-extra
        inside=(D*D/2<=S)&((np.sqrt(np.maximum(2*S-D*D,0))+D)/2<=am); viol=inside&(val<-1e-13*ab-10*h[bad][:,None]*np.minimum(1,h[bad][:,None]**.5+(0 if smooth else 1)))      # beyond the interpolation error of Q
        if viol.any(): i,j=np.argwhere(viol)[0]; st.fail='violation'; st.ex=(D[i,j],S[i,j],X[i,4],X[i,5],val[i,j]); return st
        hw=X[:,5]-X[:,4]; w0b=(X[:,4]+X[:,5])/2; cur=(A*s*t*np.maximum(w0b,1e-300)**(t-1)+2*abs(r.fk))*hw*hw/8; de=eD+eS-mn; st.minw=min(st.minw,hw.min())
        sw=(cur>.25*de)|(eD+eS+low.max(1)-mn<.4*de); out=[]      # second test: splitting (D,S) cannot repair the deficit
        if (hw<1e-10).any(): st.fail='depth-w'; st.ex=X[np.argmin(hw),:6].tolist(); return st
        if sw.any():
            Y=X[sw]; g_=tg[sw]; mid=(Y[:,4]+Y[:,5])/2
            for a,b_ in ((Y[:,4],mid),(mid,Y[:,5])):
                Z=Y.copy(); Z[:,4]=a; Z[:,5]=b_; Z[:,6:]=np.column_stack(qfun(a,b_,g_)); out.append((Z,g_))
        if (~sw).any():
            Y=X[~sw]; g_=tg[~sw]; ed=eD[~sw]; es=eS[~sw]; ra=(Y[:,1]-Y[:,0])/Dm; rb=(Y[:,3]-Y[:,2])/Sm; tiny=ed+es<1e-3*np.abs(mn[~sw]); sd=np.where(tiny,ra>=rb,ed>=es)
            if (np.maximum(ra,rb)<1e-7).any(): st.fail='depth'; st.ex=Y[np.argmax(np.maximum(ra,rb)<1e-7),:6].tolist(); return st
            Z1=Y.copy();Z2=Y.copy(); i=np.where(sd,0,2); ar=np.arange(len(Y)); mid=(Y[ar,i]+Y[ar,i+1])/2; Z1[ar,i+1]=mid; Z2[ar,i]=mid; out+=[(Z1,g_),(Z2,g_)]
        stack.append((np.concatenate([o[0] for o in out]),np.concatenate([o[1] for o in out])))
    return st
# ---------------------------------------------------------------- Kinds
def wgrid(a,b,tag=0,extra=()):
    e=sorted({a,b}|{z for z in (.02,.1,.25,.5,.75,.9,1.,1.1,1.25,1.5,2.,2.5,3.) if a<z<b}|{z for z in 3.*1.2**np.arange(1,40) if a<z<b}|{z for z in extra if a<z<b}); return [(x,y,tag) for x,y in zip(e,e[1:])]
def kind1(r,cell,par,P,tl):
    Va,Vb,y1,y2=cell; A,eta,g,th,p1=par[:5]; m=r.m; h,wc,rc,am=caps(m,r.fs,Vb); am=min(am,math.sqrt((m-1)*y2)*(1+1e-12)); R=lhs42(r,P,A,Va,Vb,y1,y2,g)
    if R<0: return ('(4.2)',R)
    cs,al,k=r.fcs,r.fal,r.fk
    if th==0 and p1==0: br=[(0.,0.)]
    else: br=[(-2*al,2*al/(m-1)),(2*al*(rc-1),0.) if al*(2*rc-2)<=al*(m/2-2+1/(m-1)) else (al*(m/2-2),al/(m-1))]
    def qf(a,b,tg):
        a0=np.array([z[0] for z in br])[tg]; a1=np.array([z[1] for z in br])[tg]; out=[]
        K=k-2*cs*th*a1+cs*th*th*a1*a1; cor=np.where(K<0,-K*(b-a)**2/4,0)     # convex part: chord minus |K|h^2/4
        for w in (a,b): sg=a0+a1*w; out+=[-k*w*w+eta*(w-1)+cs*(2*th*sg*(w-1)-th*th*sg*sg)-p1*sg-cor,g*(w-1)-g*th*sg]
        return out
    cells=[z for i in range(len(br)) for z in wgrid(0.,wc,i)]
    return boxes(r,A,P,am,m*y2*(1+1e-12),cells,qf,tl),R
def kind2(r,cell,ct,tl):
    Va,Vb,y1,y2=cell; m=r.m; h,wc,rc,am=caps(m,r.fs,Vb); am=min(am,math.sqrt((m-1)*y2)*(1+1e-12)); A=ct['A']; rho=ct.get('rho',0.); g2=ct.get('g2',0.); g=ct['g']; p1=ct['p1']; K0=r.al*r.cs; hq=arb(g2)**2/(4*arb(rho)*K0) if rho else arb(0); assert rho or g2==0
    P=list(ct['P']); q=lhs42(r,P,A,Va,Vb,y1,y2,0.,hq)
    if q<=0: return ('(4.2)',q)
    P[0]-=.97*q; R=lhs42(r,P,A,Va,Vb,y1,y2,0.,hq); assert R>=0
    K1=f_(K0*(1-arb(rho))); mu=np.array(ct['mu']); NW=len(mu); nod=-1+ct['rc']*np.arange(NW)/(NW-1); a2=am*am*(1+1e-12); 
    # mu = piecewise linear on nod, constant beyond the last node
    if rc-1>nod[-1]: nod=np.append(nod,rc-1); mu=np.append(mu,mu[-1])
    dm=np.diff(mu)/np.diff(nod); m0=mu[:-1]-dm*nod[:-1]; q2=K1-dm
    def M(w,wl,p):      # min over W in [wl/(m-1)-1, nod[-1]] of K1W^2+mu(W)(w-1-W)+pW
        w=w[:,None]; z0=wl[:,None]/(m-1)-1-1e-13; a=np.maximum(nod[None,:-1],z0); b=np.broadcast_to(nod[None,1:],a.shape); ok=b>=a; Q1=dm*(w-1)-m0+p; Q0=m0*(w-1); F=lambda z:Q0+(Q1+q2*z)*z
        ve=np.clip(-Q1/(2*np.where(q2>0,q2,1)),a,np.maximum(a,b)); o=np.minimum(np.minimum(F(a),F(b)),np.where(q2>0,F(ve),np.inf)); o=np.where(ok,o,np.inf).min(1)-1e-13*(1+np.abs(Q0).max(1)+np.abs(Q1).max(1)); return np.where(np.isfinite(o),o,1e6)
    k=r.fk
    def qf(a,b,tg):
        out=[]
        for w in (a,b): x0=M(w,a,p1); x1=M(w,a,p1-g*a2)+g*a2*(w-1); out+=[-k*w*w+2*x0,(x1-x0)/a2+g2*(w-1)]
        return out
    return boxes(r,A,P,am,m*y2*(1+1e-12),wgrid(0.,wc),qf,tl),R
def kind3(r,cell,ct,tl):
    Va,Vb,y1,y2=cell; m=r.m; h,wc,rc,am=caps(m,r.fs,Vb); am=min(am,math.sqrt((m-1)*y2)*(1+1e-12)); A=ct['A']; rho=ct['rho']; g2=ct['g2']; p1=ct['p1']; K0=r.al*r.cs; hq=arb(g2)**2/(4*arb(rho)*K0); K1=hi(K0*(1-arb(rho))); K1l=lo(K0*(1-arb(rho)))
    G=2; HN=20*G; idx=np.array(ct['idx']); F=np.array(ct['F']); assert idx[0]==0 and (np.diff(idx)>0).all() and len(idx)==len(F) and idx[-1]/20>=wc
    gr=np.arange(idx[-1]*G+1); Fg=np.interp(gr/G,idx,F); top=math.ceil((m-1)*rc*HN*(1+1e-12))+1; best=np.full(top+1,np.inf); best[0]=0; L=min(len(gr),top+1)
    for _ in range(m-1):       # min-plus convolution: exact minimum over grid rows by row sum
        nb=np.full(top+1,np.inf)
        for i in range(L): nb[i:]=np.minimum(nb[i:],best[:top+1-i]+Fg[i])
        best=nb
    W=np.arange(top+1)/HN/(m-1)-1; pad=1e-12*(np.abs(F).max()*m+K1*m*m+abs(p1)*m); r0=(2*K1l*W*W+p1*W+best/(m-1)).min()-2*K1*(1/HN/(m-1))**2/4-pad
    P=list(ct['P']); q=lhs42(r,P,A,Va,Vb,y1,y2,0.,hq,r0)
    if q<=0: return ('(4.2)',q)
    P[0]-=.97*q; R=lhs42(r,P,A,Va,Vb,y1,y2,0.,hq,r0); assert R>=0; k=r.fk; nd=idx/20
    def qf(a,b,tg):
        out=[]
        for w in (a,b): out+=[-k*w*w-g2*0-np.interp(w,nd,F),g2*(w-1)]
        return out
    e=[z for z in nd if z<wc]+[wc]; cells=[(x,y,0) for x,y in zip(e,e[1:])]     # F linear on each cell
    return boxes(r,A,P,am,m*y2*(1+1e-12),cells,qf,tl),R
def KIND(m,n,c1,cell,x,which,tl):
    Va,Vb,y1,y2=cell; kap=m/(2*(m-1)); tau=0. if not(n==m and m>=8) else min(.3,kap*math.sqrt(y1*y2)) if Va==1 else min(.3,.35*kap*(y1+y2)); r=params(m,n,tau,c1)
    if which=='ver': return kind1(r,cell,x['par'],x['P'],tl)
    ct=x['cert']; k=ct.get('kind','mu')
    return kind1(r,cell,ct['par'],ct['P'],tl) if k=='theta' else kind3(r,cell,ct,tl) if k=='row' else kind2(r,cell,ct,tl)
def C1(m,n):
    """own certificate for c1 (Lemma 2): 1-(1-2t)U-M(U)>=4c1U^2, U in [0,1]; value .999*limit is tried downwards; checked in lemmas.py"""
    if not(n==m and m>=8): return 0.
    return json.load(open(HERE+'/c1.json'))[f'{m}']
def load(m,n):
    out=[]
    for f in('ver','mu','mus'):
        fn=f'{CD}{f}_{m}_{n}.json'
        if os.path.exists(fn):
            d=json.load(open(fn)); d=[v for v in d if v['ok']] if f=='ver' else d['done']; out+=[(f,i,v['cell'],v) for i,v in enumerate(d)]
    return out
if __name__=='__main__':
    m,n=map(int,sys.argv[1:3]); sec=float(sys.argv[3]); fil=sys.argv[4] if len(sys.argv)>4 else ''; T0=time.time(); fo=f'{HERE}/ind_{m}_{n}.json'; res=json.load(open(fo)) if os.path.exists(fo) else {}; L=load(m,n); c1=C1(m,n)
    for f,i,cell,v in L:
        key=f'{f}{i}'
        if fil and not key.startswith(fil): continue
        if key in res and (res[key][0]=='ok' or res[key][1]!='time' or res[key][-1]>=40 or 'Q' in sys.argv): continue
        left=sec-(time.time()-T0)
        if left<3: break
        t1=time.time(); o=KIND(m,n,c1,cell,v,f,left); el=time.time()-t1
        if isinstance(o[0],str): res[key]=['bad',o[0],float(o[1]),el]
        else: st,R=o; res[key]=['ok',st.n,R,round(el,2)] if st.fail is None else ['bad',st.fail,st.n,str(st.ex),st.minw,left]
        if '-v' in sys.argv: print(key,cell,v.get('cert',{}).get('kind',''),res[key],round(el,1),flush=True)
        json.dump(res,open(fo,'w'))
    json.dump(res,open(fo,'w')); print((m,n),'ok',sum(z[0]=='ok' for z in res.values()),'of',len(L),'not ok',{k:z for k,z in res.items() if z[0]!='ok'} if len(res)<400 else '')
