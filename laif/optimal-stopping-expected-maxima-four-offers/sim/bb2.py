#!/usr/bin/env python3
"""Certify: n=4 iid offers, mu4=1, mu2=rho: an explicit rule (independent random thresholds C1>C2>C3 depending on rho only; draw 4
always accepted) earns >= TAU=0.80113 for every rho in [RLO,RHI].
Branch and bound over boxes in a=(a1,a2,a3), a_t=P(X<C_t).  Dual multipliers are multi-affine in a: values at the 8 corners, with
lam_t independent of a_t and kap independent of a1.  For fixed u the Lagrangian is multi-affine in (a,rho), so the bound over a box
is the minimum over corners (rho ends included).  Quartics are minimised on a grid with a second-derivative error term.
usage: bb2.py run RLO RHI STEP_NEAR NPROC OUT.jsonl TLIM_PER_INTERVAL | bb2.py test TLIM rlo,rhi ..."""
import numpy as np,sys,time,json
import scipy.sparse as sp
from scipy.optimize import linprog
TAU=0.80113;SLACK=1e-8;KS=(1,2,4);T01=np.linspace(0,1,121);NF=1200;FINE=np.linspace(0,1,NF+1)
TAB=np.array([[.50,.700,.50,.27],[.55,.677,.515,.295],[.58,.6692,.5159,.3203],[.60,.6750,.5303,.3392],[.609,.6775,.5385,.3479],[.6129,.6791,.5408,.3520],
 [.618,.6819,.5459,.3585],[.64,.6914,.5634,.3814],[.68,.7135,.5976,.4229],[.73,.745,.645,.475],[.80,.795,.720,.560],[.91,.890,.850,.720]])
def rule(rho):
    c=np.array([np.interp(rho,TAB[:,0],TAB[:,j]) for j in (1,2,3)]).round(4)
    o=np.array([-.0012,-.0004,.0004,.0012]) if .604<rho<.6235 else np.zeros(1)
    return (c[:,None]+o).round(5)
CORN=np.array([[m>>t&1 for t in range(3)] for m in range(8)])
def sub(m,t): # index of corner m with coordinate t dropped
    b=[CORN[m][s] for s in range(3) if s!=t];return b[0]+2*b[1]
class Rule:
    def __init__(s,Y):
        m=Y.shape[1];pts=sorted([(y,t) for t in range(3) for y in Y[t]]);N=[];pos=[];prev=0.;ph=np.zeros(3)
        assert Y[2].max()<Y[1].min() and Y[1].max()<Y[0].min()
        for y,t in pts:
            N.append((y-prev,0.,ph.copy(),-1));pos.append((prev,y));N.append((0.,y,ph.copy(),t));pos.append((y,y));prev=y;ph=ph.copy();ph[t]+=1/m
        s.n=len(N);s.len=np.array([a[0] for a in N]);s.y=np.array([a[1] for a in N]);s.ph=np.array([a[2] for a in N]);s.dt=np.array([[1/m if a[3]==t else 0. for t in range(3)] for a in N])
        s.lomask=np.array([[p[0]>=Y[t,-1] for t in range(3)] for p in pos]);s.himask=np.array([[p[1]<=Y[t,0] for t in range(3)] for p in pos])
    def rng(s,alo,ahi):
        lo=np.append(np.where(s.lomask,alo,0).max(1),alo.max());hi=np.append(np.where(s.himask,ahi,1).min(1),1.);return lo,np.maximum(hi,lo)
    def w(s,a):
        S=np.array([1,a[0],a[0]*a[1],a[0]*a[1]*a[2]]);return s.len*(s.ph@S[:3]+S[3])+s.y*(s.dt@S[:3]),S.sum()
    def poly(s,w,la,be,de,et): # coefficients of 1,u,u^2,u^4 of the node Lagrangians
        z=np.zeros((1,3));e=np.vstack([et,z])-np.vstack([z,et]);v=w-s.dt@la
        return np.stack([v-s.len*(be+de),-v-e[:,0],s.len*be-e[:,1],s.len*de-e[:,2]],1)
    def bound(s,alo,ahi,rlo,rhi,lo,hi,D):
        n=s.n;best=9.;dx=(hi-lo)[:n]/NF;G=lo[:n,None]+(hi-lo)[:n,None]*FINE;G2=G*G;G4=G2*G2;u=lo[n]+(1-lo[n])*FINE;du=(1-lo[n])/NF
        for m in range(8):
            a=np.where(CORN[m],ahi,alo);w,S=s.w(a);la=D['la'][m];be,de,ka,et=D['be'][m],D['de'][m],D['ka'][m],D['et'][m]
            g=S-be*(1+u)-de*(1+u)*(1+u*u)-ka*(u-a[0]);viol=max(0.,-(g.min()-8*abs(de)*du**2/8));de=de-viol-1e-12
            C=s.poly(w,la,be,de,et);f=(C[:,[1]]*G+C[:,[2]]*G2+C[:,[3]]*G4).min(1)+C[:,0]-(2*abs(C[:,2])+12*abs(C[:,3]))*dx**2/8
            best=min(best,f.sum()+la@(1-a)+min(be*rlo,be*rhi)+de)
        return best-SLACK
    def dual(s,alo,ahi,rlo,rhi,lo,hi,maxit=8,good=TAU+2e-6):
        n=s.n;ne=3*(n-1);blk=3+ne+n;nv=16+8*blk+1;W=[s.w(np.where(CORN[m],ahi,alo)) for m in range(8)];WW=np.array([w[0] for w in W]);A1=np.where(CORN[:,0],ahi[0],alo[0])
        LI=np.array([[4*t+sub(m,t) for t in range(3)] for m in range(8)]);KI=np.array([12+sub(m,0) for m in range(8)]);off=16+blk*np.arange(8) # block: be de spare et nu
        def cuts(m,i,u):
            k=len(m);r=np.arange(k);R=[];C=[];V=[]
            def ad(rr,c,v):R.append(rr);C.append(c);V.append(np.broadcast_to(v,np.shape(rr)).astype(float))
            for t in range(3):
                g=s.dt[i,t]>0;ad(r[g],LI[m[g],t],s.dt[i[g],t]*(1-u[g]))
            ad(r,off[m],s.len[i]*(1-u*u));ad(r,off[m]+1,s.len[i]*(1-u**4))
            for q,kk in enumerate(KS):
                g=i<n-1;ad(r[g],off[m[g]]+3+3*i[g]+q,u[g]**kk);g=i>0;ad(r[g],off[m[g]]+3+3*(i[g]-1)+q,-u[g]**kk)
            ad(r,off[m]+3+ne+i,1.);return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(k,nv)),WW[m,i]*(1-u)
        def top(m,u):
            k=len(m);r=np.arange(k);V=np.concatenate([1+u,(1+u)*(1+u*u),u-A1[m]]);return sp.csr_matrix((V,(np.tile(r,3),np.concatenate([off[m],off[m]+1,KI[m]]))),shape=(k,nv)),np.array([W[x][1] for x in m],float)
        ut=np.array([0,.33,.67,1]);m,i,q_=[a.ravel() for a in np.meshgrid(np.arange(8),np.arange(n),ut,indexing='ij')];L=[cuts(m,i,lo[i]+(hi-lo)[i]*q_)]
        m,q_=[a.ravel() for a in np.meshgrid(np.arange(8),ut,indexing='ij')];L.append(top(m,lo[n]+(1-lo[n])*q_))
        A3=sp.lil_matrix((16,nv));
        for m in range(8):
            a=np.where(CORN[m],ahi,alo)
            for q,r in enumerate((rlo,rhi)):
                z=2*m+q
                for t in range(3):A3[z,LI[m,t]]=-(1-a[t])
                A3[z,off[m]]=-r;A3[z,off[m]+1]=-1;A3[z,off[m]+3+ne:off[m]+blk]=-1;A3[z,nv-1]=1
        L.append((A3.tocsr(),np.zeros(16)));A=sp.vstack([l[0] for l in L]).tocsr();b=np.concatenate([l[1] for l in L])
        lb=np.full(nv,-20.);ub=np.full(nv,20.);lb[:12]=-5;ub[:12]=5;lb[12:16]=0;ub[12:16]=5
        for o in off:lb[o:o+3]=-5;ub[o:o+3]=5;ub[o+3:o+3+ne]=0;lb[o+3:o+3+ne]=-5
        cc=np.zeros(nv);cc[-1]=-1;G=lo[:n,None]+(hi-lo)[:n,None]*T01;gt=lo[n]+(1-lo[n])*T01;best=-9.;ubv=9.
        for it in range(maxit):
            q=linprog(cc,A_ub=A,b_ub=b,bounds=np.c_[lb,ub],method='highs')
            if q.status:break
            x=q.x;ubv=x[-1];D=dict(la=x[LI],be=x[off],de=x[off+1],ka=np.maximum(x[KI],0),et=[np.minimum(x[o+3:o+3+ne],0).reshape(-1,3) for o in off]);v=s.bound(alo,ahi,rlo,rhi,lo,hi,D);best=max(best,v)
            if best>=TAU or ubv<good:break
            M=[];I=[];U=[];MT=[];UT=[]
            for m in range(8):
                P=s.poly(WW[m],D['la'][m],D['be'][m],D['de'][m],D['et'][m]);f=P[:,[0]]+P[:,[1]]*G+P[:,[2]]*G**2+P[:,[3]]*G**4;j=f.argmin(1);nu=x[off[m]+3+ne:off[m]+blk];z=np.where(f[range(n),j]<nu-1e-8)[0]
                M+=[m]*len(z);I+=list(z);U+=list(G[z,j[z]]);g=W[m][1]-D['be'][m]*(1+gt)-D['de'][m]*(1+gt)*(1+gt**2)-D['ka'][m]*(gt-A1[m]);jt=g.argmin()
                if g[jt]<-1e-9:MT.append(m);UT.append(gt[jt])
            L=[(A,b)]
            if M:L.append(cuts(np.array(M),np.array(I),np.array(U)))
            if MT:L.append(top(np.array(MT),np.array(UT)))
            if len(L)==1:break
            A=sp.vstack([l[0] for l in L]).tocsr();b=np.concatenate([l[1] for l in L])
        return best,ubv
def prove(rlo,rhi,tlim=1e9,amin=1/4096,Y=None):
    R=Rule(rule((rlo+rhi)/2) if Y is None else Y);t0=time.time();st=[(np.array([i,j,k])/4,np.array([i+1,j+1,k+1])/4) for i in range(4) for j in range(i+1) for k in range(j+1)];nb=0;worst=9.;vol=0.
    while st:
        alo,ahi=st.pop()
        if alo[1]>=ahi[0] and alo[1]>0 and alo[1]>ahi[0] or alo[2]>ahi[1]:continue
        nb+=1;lo,hi=R.rng(alo,ahi);v,ub=R.dual(alo,ahi,rlo,rhi,lo,hi)
        if v>=TAU:worst=min(worst,v);vol+=np.prod(ahi-alo);continue
        t=int(np.argmax(ahi-alo))
        if time.time()-t0>tlim or (ahi-alo)[t]<amin:return False,nb,'open %d vol %.4f'%(len(st),vol),alo.tolist(),ahi.tolist(),float(ub),float(v)
        mid=(alo[t]+ahi[t])/2;h1=ahi.copy();h1[t]=mid;l2=alo.copy();l2[t]=mid;st+=[(alo,h1),(l2,ahi)]
    return True,nb,float(worst)
def task(a):
    t=time.time();r=prove(*a);return a[0],a[1],r,round(time.time()-t,1)
if __name__=='__main__':
    if sys.argv[1]=='test':
        for s in sys.argv[3:]:print(task(tuple(map(float,s.split(',')))+(float(sys.argv[2]),)),flush=True)
