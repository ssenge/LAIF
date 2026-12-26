# Independent verifier of stored dual certificates. Exact integers for all coefficients, floats only for grid evaluation of quartics
# with an a-priori rounding bound. No import of bb2. Claim checked: reward >= 0.80113 for every law with mu4=1, mu2=rho in [lo,hi]/1e5.
import pickle,sys,time,os,json
from fractions import Fraction as Fr
import numpy as np
Q=2**40; A=2**13; Z=10**5*4*Q; EPS=2.0**-53; N=1200
TAU=Fr(80113,10**5)
CORN=[[m>>t&1 for t in range(3)] for m in range(8)]
def nodes(Y):
    # list: (kind,len/y, passed counts per t (out of k), atom t)
    k=len(Y[0]);assert all(len(y)==k for y in Y) and 4%k==0
    assert min(Y[2])>0 and max(Y[2])<min(Y[1]) and max(Y[1])<min(Y[0])
    f=4//k;pts=sorted((y,t) for t in range(3) for y in Y[t]);out=[];prev=0;c=[0,0,0]
    for y,t in pts:
        out.append((y-prev,0,tuple(c),-1,prev,y)); out.append((0,y,tuple(c),t,y,y)); c[t]+=f; prev=y
    return out,f
def leafcheck(Y,nd,f,rlo,rhi,alo,ahi,D):
    n=len(nd);Alo=[int(a*A) for a in alo];Ahi=[int(a*A) for a in ahi]
    assert [a/A for a in Alo]==list(alo) and [a/A for a in Ahi]==list(ahi)
    # range of u=F at each node, implied by a_t=avg_j F(C_tj-)
    lo=[max([0]+[Alo[t] for t in range(3) if p0>=max(Y[t])]) for *_,p0,p1 in nd]
    hi=[min([A]+[Ahi[t] for t in range(3) if p1<=min(Y[t])]) for *_,p0,p1 in nd]
    hi=[max(a,b) for a,b in zip(lo,hi)]; tl=max(Alo)
    la,be,de,ka,et=(D[k].tolist() for k in('la','be','de','ka','et'))
    # multi-affine structure requirements
    for m in range(8):
        assert ka[m]>=0 and ka[m]==ka[m^1] and all(la[m][t]==la[m^(1<<t)][t] for t in range(3)) and all(e<=0 for r in et[m] for e in r)
    GL=np.array(lo)/A;GH=np.array(hi)/A;g=np.linspace(0,1,N+1);G=GL[:,None]+(GH-GL)[:,None]*g;G[:,-1]=GH;dx=(GH-GL)/N*(1+1e-9);G2=G*G;G4=G2*G2
    U=tl/A+(1-tl/A)*g;U[-1]=1.;dU=(1-tl/A)/N*(1+1e-9);res=None
    for m in range(8):
        a=[(Ahi if CORN[m][t] else Alo)[t] for t in range(3)]
        S=[A**3,a[0]*A*A,a[0]*a[1]*A,a[0]*a[1]*a[2]] # /2^39
        # tail:  (S1+..+S4)(1-u) - be(1-u^2) - de(1-u^4) - ka (1-u)(u-a1) = (1-u) g(u)
        ST=sum(S)/A**3;b,d,k=be[m]/Q,de[m]/Q,ka[m]/Q
        gg=ST-b*(1+U)-d*(1+U)*(1+U*U)-k*(U-a[0]/A)
        low=gg.min()-abs(d)*dU**2-1e-12*(1+abs(b)+abs(d)+abs(k)) # |g''|<=8|de|
        dm=de[m]-(int(max(0.,-low)*Q*1.0000001)+2 if low<0 else 0)  # lowering de by v raises g by >=v
        C=[]; c0s=0
        for i,(L,y,ph,t,_,_) in enumerate(nd):
            W=2*(L*(sum(ph[s]*S[s] for s in range(3))+4*S[3])+(y*f*S[t] if t>=0 else 0))  # scale Z
            lt=la[m][t]*f*10**5 if t>=0 else 0
            v=W-lt; e=[(et[m][i][q] if i<n-1 else 0)-(et[m][i-1][q] if i>0 else 0) for q in range(3)]
            c0s+=v-4*L*(be[m]+dm)
            C.append([(-v-4*10**5*e[0])/Z,(4*L*be[m]-4*10**5*e[1])/Z,(4*L*dm-4*10**5*e[2])/Z])
        C=np.array(C);F=C[:,[0]]*G+C[:,[1]]*G2+C[:,[2]]*G4;R=abs(C).sum(1)
        mn=F.min(1)-(2*abs(C[:,1])+12*abs(C[:,2]))*(1+1e-9)*dx**2/8-20*EPS*R-1e-15
        flo=Fr(float(mn.sum()-1e-13*(1+abs(mn).sum())))
        tot=Fr(c0s,Z)+flo+sum(Fr(la[m][t],Q)*(1-Fr(a[t],A)) for t in range(3))+min(Fr(be[m],Q)*Fr(r,10**5) for r in(rlo,rhi))+Fr(dm,Q)
        res=tot if res is None else min(res,tot)
    return res
def covered(lo,hi,S):
    if lo[1]>hi[0] or lo[2]>hi[1]: return 1
    if (tuple(lo),tuple(hi)) in S: return 1
    w=[h-l for l,h in zip(lo,hi)];t=w.index(max(w))
    if w[t]<=1/8192: return 0
    mid=(lo[t]+hi[t])/2;h=list(hi);h[t]=mid;l=list(lo);l[t]=mid
    return covered(lo,h,S) and covered(l,hi,S)
if __name__=='__main__':
    t0=time.time();fs=sorted(os.listdir('leaf'));r=50500;wo=9;nl=0;i0,i1=int(sys.argv[1]),int(sys.argv[2])
    for j,fn in enumerate(fs):
        d=pickle.load(open('leaf/'+fn,'rb'));assert d['lo']==r;r=d['hi']
        if not i0<=j<i1: continue
        nd,f=nodes(d['Y']);S={(tuple(a),tuple(b)) for a,b,_ in d['leaf']}
        assert all(covered([i/4,k/4,l/4],[(i+1)/4,(k+1)/4,(l+1)/4],S) for i in range(4) for k in range(i+1) for l in range(k+1)),'cover '+fn
        for a,b,D in d['leaf']:
            v=leafcheck(d['Y'],nd,f,d['lo'],d['hi'],a,b,D);nl+=1
            if v<TAU: print('BELOW',fn,a,b,float(v))
            wo=min(wo,v)
    print('files',i0,min(i1,len(fs)),'leaves',nl,'min bound %.10f'%float(wo),'>=TAU',wo>=TAU,'rho end',r,round(time.time()-t0,1))
