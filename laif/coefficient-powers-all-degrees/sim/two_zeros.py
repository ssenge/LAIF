# certificate: T_p((X+1)^m (X+c)^k) has n simple negative zeros for c in (0,c1], p in [2,p1]
# usage: two_zeros.py m k p1num p1den ; resumes from ckpt
import numpy as np, sys, time, json, os
from math import comb
from flint import arb, acb, acb_poly, ctx
ctx.prec=80
def polys(m,k): # a_j(c) = sum_i C(k,i) c^(k-i) C(m,j-i)
    return [[(k-i,comb(k,i)*comb(m,j-i)) for i in range(k+1) if 0<=j-i<=m] for j in range(m+k+1)]
def pts(m,k,pl,c,p,js):   # heuristic choice only; correctness is checked in ball arithmetic
    n=m+k; la=np.log(np.array([sum(q*c**e for e,q in P) for P in pl])); J=np.arange(n+1)
    def S(g):
        U=la[None]+g[:,None]*J; U-=U.max(1,keepdims=True); return ((-1.)**J*np.exp(p*U)).sum(1)
    lc=np.log(c); g=np.concatenate([np.linspace(-3.5,3.5,1401)] if lc<-20 else [np.linspace(lc-3.5,min(lc+3.5,-3.5),1401),np.linspace(max(lc-3.5,-3.5),3.5,1401)] if lc<-7 else [np.linspace(lc-3.5,3.5,2801)])
    v=S(g); lobes=[]; b=0      # maxima of |S| on the intervals between sign changes
    for e in list(np.where(v[1:]*v[:-1]<0)[0]+1)+[len(v)]:
        i=b+abs(v[b:e]).argmax(); lobes.append((float(g[i]),float(abs(v[i])),int(np.sign(v[i])))); b=e
    off=n-len(lobes)+1         # last lobe belongs to index n
    out=[]
    for j in js:
        q=j-off
        if not 0<=q<len(lobes) or lobes[q][2]!=(-1)**j: return [(0.,-1.)]*len(js)
        out.append(lobes[q][:2])
    return out
def ball(lo,hi): return arb((lo+hi)/2,(hi-lo)/2*(1+1e-9)+1e-14)
def certify(m,k,pl,L,P,js):   # L=(l0,l1) log c box, P p-box ; mean value form
    n=m+k; lc,pc=(L[0]+L[1])/2,(P[0]+P[1])/2; pt=pts(m,k,pl,float(np.exp(lc)),pc,js)
    if min(b for _,b in pt)<=0: return False
    if any(pt[i][0]>=pt[i+1][0] for i in range(len(pt)-1)): return False
    lB,pB=ball(*L),ball(*P); c0=arb(lc).exp(); cB=lB.exp(); dl=lB-arb(lc); dp=pB-arb(pc)
    A0=[sum((q*c0**e for e,q in Q),arb(0)) for Q in pl]; AB=[sum((q*cB**e for e,q in Q),arb(0)) for Q in pl]
    DB=[sum((q*e*cB**e for e,q in Q),arb(0)) for Q in pl]; l0=[x.log() for x in A0]; lb=[x.log() for x in AB]; r=[d/x for d,x in zip(DB,AB)]
    for j,(g,_) in zip(js,pt):
        g=arb(float(g)); s=arb(0); sp=arb(0); sl=arb(0)
        for i in range(n+1):
            sg=-1 if (i-j)&1 else 1
            u0=l0[i]-l0[j]+g*(i-j); s+=sg*(arb(pc)*u0).exp()
            u=lb[i]-lb[j]+g*(i-j); v=(pB*u).exp(); sp+=sg*v*u; sl+=sg*v*pB*(r[i]-r[j])
        if not s+sp*dp+sl*dl>0: return False
    return True
def small(m,k,cmax,P):  # scale one, c in [0,cmax]: indices k..n-1
    n=m+k; pl=polys(m,k); pc=(P[0]+P[1])/2; pB=ball(*P); dp=pB-arb(pc)
    js=list(range(k+1,n)); pt=pts(m,k,pl,1e-300 if k==0 else 1e-30,pc,js) if js else []
    pt=[(-4.0,1)]+pt    # index k at rho=e^-4
    if any(pt[i][0]>=pt[i+1][0] for i in range(len(pt)-1)): return False
    for j,(g,_) in zip([k]+js,pt):
        g=arb(float(g)); z=arb(comb(m,j-k)); s=arb(0); sp=arb(0); err=arb(0); c=arb(cmax)
        for i in range(n+1):
            hi=sum((q*c**e for e,q in pl[i]),arb(0)); w=(g*(i-j)).exp()/z; U=hi*w; sg=-1 if (i-j)&1 else 1
            if i>=k:
                u0=arb(comb(m,i-k))*w; l=u0.log(); s+=sg*(arb(pc)*l).exp(); sp+=sg*(pB*l).exp()*l; lo=u0
            else: lo=arb(0)
            M=max(1.0,float(U.upper())*(1+1e-9)); err+=4*arb(M)**3*(U-lo)      # |U^p-lo^p| <= p max(1,U)^(p-1) (U-lo)
        if not s+sp*dp-err>0: return False
    return True
def cover1(f,a,b,mn):
    st=[(a,b)]; c=0
    while st:
        x,y=st.pop()
        if f((x,y)): c+=1; continue
        if y-x<mn: return None
        st+=[((x+y)/2,y),(x,(x+y)/2)]
    return c
if __name__=='__main__':
    m,k=int(sys.argv[1]),int(sys.argv[2]); p1=float(sys.argv[3]); n=m+k; t0=time.time(); pl=polys(m,k); T=float(sys.argv[4]) if len(sys.argv)>4 else 52
    fn=f'two_{m}_{k}.json'
    if os.path.exists(fn): D=json.load(open(fn))
    else:
        cm=3e-4   # cm*e^4 < e^-4: the points of the two scales are ordered
        while True:
            q=[cover1(lambda P:small(a,b,cm,P),2.,p1,1e-3) for a,b in ((m,k),(k,m))]
            if None not in q: break
            cm/=2
            if cm<1e-9: print('small c fails',m,k); sys.exit(1)
        c1=min(1/3,k/(m+1))*(1+1e-9)+1e-9; D=dict(cmax=cm,boxes_small=q,st=[[float(np.log(cm)-1e-9),float(np.log(c1)+1e-9),2.,p1]],done=0,minw=9.)
    while D['st'] and time.time()-t0<T:
        a,b,x,y=D['st'].pop()
        if certify(m,k,pl,(a,b),(x,y),list(range(1,n))): D['done']+=1; D['minw']=min(D['minw'],y-x,b-a); continue
        if max(b-a,y-x)<1e-5: print('STUCK',m,k,a,x); sys.exit(1)
        if b-a>y-x: D['st']+=[[(a+b)/2,b,x,y],[a,(a+b)/2,x,y]]
        else: D['st']+=[[a,b,(x+y)/2,y],[a,b,x,(x+y)/2]]
    json.dump(D,open(fn,'w')); fr=1-sum((s[1]-s[0])*(s[3]-s[2]) for s in D['st'])/((p1-2)*(np.log(min(1/3,k/(m+1)))-np.log(D['cmax'])))
    print(m,k,'cmax',D['cmax'],'boxes',D['done'],'left',len(D['st']),'area done %.3f'%fr,'minw %.2g'%D['minw'],'COMPLETE' if not D['st'] else '',round(time.time()-t0),flush=True)
