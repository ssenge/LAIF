"""Lemma 3 on C5, q=2, coefficient C_S(y)=2^-k prod y_v * X_{s1}(v1) (one background factor), all S of size k, J=[1,2].
cbar_S is replaced by an unbiased copy: the events on the irrelevant segments are resampled independently."""
import numpy as np, itertools, time
from numba import njit
from scipy.linalg import expm
n=5; th=.5; s1=.8; v1=0; J0=1.; t=2.2
@njit
def sim(seed,N,Ss,k,fm):
    np.random.seed(seed); m=len(Ss); nb=40   # shortcut: batch means for the errors, enough for a z-score
    id_=np.zeros((nb,m)); tot=np.zeros(nb); dia=np.zeros(nb); d0=np.zeros(nb); d1=np.zeros(nb); w1=np.zeros(nb); cnt=np.zeros(nb); nirr=0
    for it in range(N):
        b=it%nb; cnt[b]+=1
        T=np.empty(200);V=np.empty(200,np.int64);R=np.empty(200,np.int64);C=np.empty(200); E=0;x=0.
        while True:
            x+=np.random.exponential(1/n)
            if x>t: break
            T[E]=x;V[E]=np.random.randint(n);C[E]=2*np.random.randint(2)-1
            R[E]=-1 if np.random.random()<th else (V[E]+2*np.random.randint(2)-1)%n
            E+=1
        X0=2.*np.random.randint(0,2,n)-1
        def_=np.ones(n)
        f=1.
        for u in range(n):                     # colour of u at time t
            if fm>>u&1:
                c=u;val=0.
                for e in range(E-1,-1,-1):
                    if V[e]==c:
                        if R[e]<0: val=C[e];break
                        c=R[e]
                f*=val if val!=0 else X0[c]
        ss=J0+np.random.random(2); Vs=np.zeros((2,m)); W=np.zeros((2,m)); K=np.ones((2,m)); ok=np.zeros((2,m)); AA=np.zeros((2,m)); last=np.zeros((2,m,n),np.int64); lm=np.zeros((2,m))
        for a in range(2):
            s=ss[a]; hit=np.zeros(n,np.bool_)
            for u in range(n):
                c=u;al=True
                for e in range(E-1,-1,-1):
                    if T[e]<s: break
                    if V[e]==c:
                        if R[e]<0: al=False;break
                        c=R[e]
                if al: hit[c]=True
            for j in range(m):
                S=Ss[j]; rel=np.ones(n,np.bool_); ev=np.full(n,-1.)
                for v in range(n):
                    if S>>v&1: rel[v]=False
                for e in range(E-1,-1,-1):
                    if T[e]<s and rel[V[e]] and R[e]>=0 and not rel[R[e]]:
                        rel[R[e]]=True; ev[R[e]]=T[e]
                A=True;H=True;y=1.;kp=1.;l=99.
                for v in range(n):
                    if not S>>v&1: continue
                    A=A and hit[v]
                    g=-1
                    for e in range(E-1,-1,-1):
                        if T[e]<s and V[e]==v: g=e;break
                    last[a,j,v]=g
                    if ev[v]<0: kv=th*(1-np.exp(-s))+np.exp(-s)
                    else: kv=th*(1-np.exp(-(s-ev[v])))
                    kp*=kv; l=min(l,s-ev[v] if ev[v]>=0 else 99.)
                    if g<0: H=H and ev[v]<0; y*=X0[v]
                    else: H=H and T[g]>ev[v] and R[g]<0; y*=C[g]
                W[a,j]=1/kp if H else 0.; K[a,j]=kp; AA[a,j]=A; lm[a,j]=l
                if H and A:                    # resampled irrelevant segments, colour at (v1,s1)
                    c=v1;now=s1;val=0.
                    if S>>c&1 and ev[c]<s1: nirr+=1
                    while True:
                        if S>>c&1 and now>ev[c]:   # irrelevant: fresh event (independent increments; each segment is read downwards once)
                            lo=max(ev[c],0.); z=now-np.random.exponential(1.)
                            if z<lo:
                                if ev[c]<0: val=2.*np.random.randint(2)-1;break
                                now=lo; continue
                            now=z
                            if np.random.random()<th: val=2.*np.random.randint(2)-1;break
                            c=(c+2*np.random.randint(2)-1)%n
                        else:
                            g=-1
                            for e in range(E-1,-1,-1):
                                if T[e]<=now and V[e]==c and T[e]<s: g=e;break
                            if g<0: val=X0[c];break
                            if R[g]<0: val=C[g];break
                            now=T[g];c=R[g]
                    Vs[a,j]=W[a,j]*y*val
                w1[b]+=W[a,j]/(2*m)
                id_[b,j]+=f*Vs[a,j]/2
        tot[b]+=Vs[0].sum()*Vs[1].sum(); dia[b]+=(Vs[0]*Vs[1]).sum()
        hi=1 if ss[1]>ss[0] else 0; r=abs(ss[1]-ss[0])
        for j in range(m):
            if AA[hi,j]:
                same=True
                for v in range(n):
                    if Ss[j]>>v&1 and last[0,j,v]!=last[1,j,v]: same=False
                if same: d0[b]+=W[0,j]*W[1,j]
                if lm[hi,j]>r: d1[b]+=np.exp(-k*r)/K[hi,j]
    for q in (tot,dia,d0,d1,w1): q/=cnt
    for j in range(m): id_[:,j]/=cnt
    return id_,tot,dia,d0,d1,w1,nirr
def exact(Ss,fm):
    X=np.array(list(itertools.product((-1.,1.),repeat=n))); N=2**n; L=np.zeros((N,N)); ix=lambda x:int(((x>0)*2**np.arange(n-1,-1,-1)).sum())
    for i,x in enumerate(X):
        for v in range(n):
            for c,r in ((1,th/2),(-1,th/2),(x[(v+1)%n],(1-th)/2),(x[v-1],(1-th)/2)):
                y=x.copy();y[v]=c;L[i,ix(y)]+=r
    L-=np.diag(L.sum(1)); par=lambda M:np.prod([X[:,v] for v in range(n) if M>>v&1],axis=0)
    f=par(fm); g,wg=np.polynomial.legendre.leggauss(8); out=np.zeros(len(Ss)); row=expm(s1*L).mean(0)*X[:,v1]
    for z,wz in zip(g,wg):
        s=J0+(z+1)/2; h=expm((t-s)*L)@f; ro=row@expm((s-s1)*L)
        for j,S in enumerate(Ss):
            vs=[v for v in range(n) if S>>v&1]; Th=np.zeros(N)
            for i,x in enumerate(X):
                for ys in itertools.product((-1.,1.),repeat=len(vs)):
                    y=x.copy();y[vs]=ys;Th[i]+=np.prod(ys)*h[ix(y)]/2**len(vs)
            out[j]+=wz/2*(ro@Th)
    return out
se=lambda a:a.std(0,ddof=1)/len(a)**.5
for k,fm,N in ((2,0b00111,3000000),(3,0b01111,3000000)):
    Ss=np.array([S for S in range(2**n) if bin(S).count('1')==k]); t0=time.time()
    i,tot,dia,d0,d1,w1,nirr=sim(k,N,Ss,k,fm); ex=exact(Ss,fm); z=(i.mean(0)-ex)/se(i)
    r=(np.arange(4000)+.5)/4000
    bound=len(Ss)*2**k*th**-k*np.exp(-k*th*(t-J0-1))*(2*(1-r)*(2+4*np.log(1/r))**k).mean()
    nm=sum(len(list(itertools.combinations(range(b),k))) for b in range(k,k+2))
    print(f"k={k} f-mask={fm:05b} N={N} ({time.time()-t0:.0f}s)  E W={w1.mean():.4f}+-{se(w1):.4f}; (v1,s1) on an irrelevant segment {nirr} times")
    for S,e,m_,s_,zz in zip(Ss,ex,i.mean(0),se(i),z): print(f"   S={S:05b} exact {e:+.5f}  E[f V] {m_:+.5f}+-{s_:.5f}  z={zz:+.1f}")
    print(f"   E|int V|^2 = {tot.mean():.3f}+-{se(tot):.3f}; same-S part {dia.mean():.3f}+-{se(dia):.3f}; same points {d0.mean():.3f}+-{se(d0):.3f} vs formula {d1.mean():.3f}+-{se(d1):.3f}; Lemma 3 bound, one mask {bound:.0f}, times {nm} masks {nm*bound:.0f}",flush=True)
