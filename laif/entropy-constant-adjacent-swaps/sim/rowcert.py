# Kind 3 certificates for classes V in [Va,Vb], Va>1 (PROOF.md, Section 4).  F piecewise linear on nodes h*idx.
import sys,math,numpy as np
sys.path.insert(0,sys.path[0]); from fc import *; import verify as ve
from scipy.sparse import csr_matrix
from flint import arb
HN=20      # grid 1/HN
def nodes(wcap):
    a=list(range(0,12))+list(range(12,35))+list(range(36,60,2)); top=math.ceil(wcap*HN*(1+1e-9))
    x=60
    while x<top: a.append(x); x=max(x+3,int(x*1.09))
    a=[z for z in a if z<top-1]+[top]; return np.array(a)
def dp(F,idx,m,top,K1,near=0):
    """min over node rows with sum<=top of 2 K1 W^2+mean F; F integer array (python ints fit in int64) or float; returns value array per sum and argmin rows"""
    big=2**61 if F.dtype==np.int64 else 1e18; best=np.full(top+1,big,dtype=F.dtype); best[0]=0; back=[]
    for _ in range(m-1):
        nb=np.full(top+1,big,dtype=F.dtype); bk=np.zeros(top+1,int)
        for q,(i,f) in enumerate(zip(idx,F)):
            if i>top: break
            c=np.where(best[:top+1-i]<big//2 if F.dtype==np.int64 else best[:top+1-i]<1e17,best[:top+1-i]+f,big); u=c<nb[i:]; nb[i:]=np.where(u,c,nb[i:]); bk[i:]=np.where(u,q,bk[i:])
        best=nb; back.append(bk)
    return best,back
def rows(best,back,idx,sums):
    out=[]
    for s in sums:
        r=[]; t=s
        for bk in back[::-1]: q=bk[t]; r.append(q); t-=idx[q]
        out.append(r)
    return out
def optimise(c,y1,y2,N=15,iters=40,rho=.5,extra=()):
    from mucert import vopt
    m=c.m;s=c.s;t=c.t;K=(m-1)/(m-2)*c.cs; K2=rho*K; K1=K-K2; L=.02*t; idx=nodes(c.wcap); w=idx/HN; Nw=len(w); top=math.ceil((m-1)*c.rc*HN*(1+1e-9))
    am=min(c.amax,((m-1)*y2)**.5); u=np.linspace(-1,1,N)*am; a,b=np.meshgrid(u,u); q=(a<=b)&(a+b>=-1e-12); a=a[q];b=b[q];D=b-a;S=a*a+b*b; e_=np.linspace(.06,1,25)*am; D=np.append(D,2*e_); S=np.append(S,2*e_**2*.95); D=np.append(D,0*e_); S=np.append(S,2*e_**2)
    D=np.append(D,[z[0] for z in extra]); S=np.append(S,[z[1] for z in extra]); q=S<=m*y2*1.02; D=D[q];S=S[q]; co=basis(D,S); G=len(D); yr=max(y2,.02); sc=yr**np.array([0,1,1,2,2,2.])
    iF,iP=1,1+Nw; ic,iu,ir,ng,nh=iP+6,iP+7,iP+8,iP+9,iP+10; ip=iP+11; nv=iP+12; I=[];J=[];X=[];rh=[]; r=0
    def add(row,h):
        nonlocal r
        for j,x in row: I.append(r);J.append(j);X.append(x)
        rh.append(h); r+=1
    for V in np.linspace(c.Va,c.Vb,5): add([(ic,1),(0,V)],V**(2/s))
    for y in (y1,(y1+y2)/2,y2):
        for e in c.erng(y): add([(iu,1),(ic,-1),(ir,-1),(nh,2*e)]+[(iP+j,-x) for j,x in enumerate(c.mom(y,e)/sc)],-c.s0+c.k)
    for z in np.linspace(0,1,31)**2*1.5: add([(ng,2*z),(nh,-4*K2)],z*z)
    gi=np.arange(idx[-1]+1); gw=gi/HN; gc=np.clip(np.searchsorted(idx,gi,side='right')-1,0,Nw-2); gf=(gi-idx[gc])/(idx[gc+1]-idx[gc])
    def addrow(rw,node=True):
        if node: rw=[idx[q] for q in rw]
        W=gw[rw].mean()-1; d={}
        for z in rw:
            for q,u_ in ((gc[z],1-gf[z]),(gc[z]+1,gf[z])):
                if u_: d[q]=d.get(q,0)+u_/(m-1)
        add([(ir,1),(ip,-W)]+[(iF+q,-x) for q,x in d.items()],2*K1*W*W)
    for q in range(Nw): 
        if w[q]<=c.rc: addrow([q]*(m-1))
        for z in (0,11,15,19):
            if w[q]+(m-2)*w[z]<=(m-1)*c.rc: addrow([q]+[z]*(m-2))
    ob=np.zeros(nv); ob[iu]=-1; bd=[(.2,8)]+[(None,None)]*Nw+[(-50,50)]*6+[(None,None)]*3+[(0,3.),(0,None),(-9,9)]; A=2/s*((c.Va+c.Vb)/2)**(2/s-1); best=None; DD=D[:,None]
    wp=np.unique(np.concatenate([w,(w[1:]+w[:-1])[w[1:]<3]/2,[.002,.006,.012,.018,.035]])); ce=np.clip(np.searchsorted(w,wp,side='right')-1,0,Nw-2); fr=(wp-w[ce])/(w[ce+1]-w[ce]); ww=wp[None,:]; Np=len(wp)   # F is linear between nodes, so test points inside the cells too
    for it in range(iters):
        v=vopt(c,A,ww,DD); l=((ww+v)**s+(ww-v)**s)/2; fix=-c.k*ww**2-c.lm*v*v+c.ca*(v-DD)**2
        if it:
            sl=A*l+fix+x[ng]*S[:,None]*(ww-1)-np.interp(wp,w,x[iF:iP])[None,:]-(co@(x[iP:iP+6]/sc))[:,None]; tru=min(sl.min(),0); bv,bk=dp(np.interp(gw,w,x[iF:iP]),gi,m,top,K1); W=np.arange(top+1)/HN/(m-1)-1; rv=bv/(m-1)+2*K1*W*W+x[ip]*W; rt=min(rv.min()-x[ir],0)
            h_=x[ng]**2/(4*K2); val=x[iu]+tru+rt-2*c.erng(y2)[1]*max(0,h_-x[nh])
            if best is None or val>best[0]: best=(val,A,x.copy(),rv.min())
            if val>.85*x[iu] : break
            sel=np.argwhere(sl<np.minimum(-1e-12,np.sort(sl,1)[:,[2]]+1e-12)); o=np.argsort(rv)[:60:4]
            for rw in rows(bv,bk,gi,[z for z in o if rv[z]<x[ir]-1e-12]): addrow(rw,False)
        else: sel=np.argwhere(np.ones((G,Np),bool))
        for g,i in sel: add([(0,-l[g,i]),(iF+ce[i],1-fr[i]),(iF+ce[i]+1,fr[i]),(ng,-S[g]*(wp[i]-1))]+[(iP+j,co[g,j]/sc[j]) for j in range(6)],fix[g,i])
        R=linprog(ob,csr_matrix((X,(I,J)),shape=(r,nv)),rh,bounds=bd,method='highs')
        if R.status!=0: break
        x=R.x; A=x[0]
        if x[iu]<.1*L: return x[iu]/L,None
    if best is None: return -9,None
    val,A,x,r0=best
    return val/L,dict(kind='row',idx=[int(z) for z in idx],A=float(A),F=[float(z) for z in x[iF:iP]],P=[float(z) for z in x[iP:iP+6]/sc],g2=float(x[ng]),rho=rho,p1=float(x[ip]))
def check(r,c,ct,Va,Vb,y1,y2,em):
    from mucert import cellmin
    m=r.m; h,wcap,am=r.caps(c,Vb); am=min(am,math.sqrt((m-1)*y2)*(1+1e-9)); L=.02*c.t; idx=np.array(ct['idx']); assert idx[0]==0 and (np.diff(idx)>0).all() and idx[-1]/HN>=wcap and len(idx)==len(ct['F'])
    K=r.al*r.cs; K1=K*(1-arb(ct['rho'])); hq=arb(ct['g2'])**2/(4*arb(ct['rho'])*K); g2=arb(ct['g2'])
    # row problem in integers: F_=floor(2^50 F)
    top=math.ceil((m-1)*r.rc*HN*(1+1e-9))+1; p1=arb(ct['p1']); F_=[]          # F on all multiples of 1/HN, rounded down to multiples of 2^-50
    for q in range(len(idx)-1):
        d_=int(idx[q+1]-idx[q])
        for j in range(d_+(q==len(idx)-2)): F_.append(math.floor(ve.lo((arb(ct['F'][q])*(d_-j)+arb(ct['F'][q+1])*j)/d_)*2**44))
    F_=np.array(F_,dtype=np.int64); gi=np.arange(idx[-1]+1); assert len(F_)==len(gi); assert abs(F_).max()*m<2**60
    bv,_=dp(F_,gi,m,top,None); WW=lambda s_:arb(int(s_))/HN/(m-1)-1
    r0=min(ve.lo(arb(int(bv[s_]))/2**44/(m-1)+2*K1*WW(s_)**2+p1*WW(s_)) for s_ in range(top+1) if bv[s_]<2**60)
    # a minimising row has at most one entry off the nodes, on a grid cell of length de (F is linear there); on it 2K1W^2 >= chord-2K1(de/(m-1))^2/4
    de=arb(1)/HN; r0=ve.lo(arb(r0)-2*K1*(de/(m-1))**2/4)
    cells=[]
    for q in range(len(idx)-1):
        w1,w2=idx[q]/HN,idx[q+1]/HN; n=max(1,math.ceil((w2-w1)/max(.1,.04*w1))); a1,a2=arb(int(idx[q]))/HN,arb(int(idx[q+1]))/HN; fs=(arb(ct['F'][q+1])-arb(ct['F'][q]))/(a2-a1); fc_=arb(ct['F'][q])-fs*a1
        for i in range(n):
            u1=w1+(w2-w1)*i/n; u2=w1+(w2-w1)*(i+1)/n if i<n-1 else w2; U1,U2=arb(u1),arb(u2)
            cells.append((u1,u2,-r.k*(U1+U2)-fs,g2,r.k*U1*U2-fc_,-g2))
    P=list(ct['P']); RH=lambda P:ve.rhs(r,[arb(P[0])+arb(r0),P[1],P[2],arb(P[3])-hq,P[4],P[5]],ct['A'],0.,Va,Vb,y1,y2,em)
    q=RH(P); P[0]-=.95*q; ct['Pv']=list(P); ct['r0v']=r0; T,_=ve.T_of(P,r.ca); _,neg=ve.T_of(P,r.ca); q=RH(P)
    if q<0: return False,('rhs',q/L)
    ve.SM[0]=m*y2; n,f=ve.quad(cellmin(r,ct['A'],cells),T,neg,am,20000,2); return f is None,(round(q/L,4),n,f)
