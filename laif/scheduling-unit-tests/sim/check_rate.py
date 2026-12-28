"""Checks for section 4.7 of PROOF.md (algorithm RATE). (1) constants; (2) Lemma 10 on random class laws (u and p dependent) with keys that are correct only up to delta:
E d by enumerating all outcome pairs, both tie orders; also max(1, min p) <= d <= max(10, 2 + min p); (3) INC: d <= min m + 4; (4) simulation of RATE; (5) size of the guarantee."""
import math, random, sys, time
import numpy as np
S5=math.sqrt(5);PHI=(1+S5)/2;R=(27+6*math.sqrt(3))/23;RHO=(1+math.sqrt(3+2*S5))/2;D0=1/16
# --- (1) constants
assert 2*R+2<5.3 and R*49/8>9 and R*(1+7*(1-(1+D0)/8)**2)>10 and 2*8*(1+D0)<=17
for a in np.linspace(1,8,701):
    for b in np.linspace(1,a,50): assert a/b-1-R*(1-1/a)*(a-2*b+1)/b<=R+1e-12
t=(RHO-R)/50; assert 19*t<=3/8 and (1+5.3/6)*19+20*(8-R+.2)*613/19**3<49 and 361*t*t<1
def dpair(i,j,first):
    """i,j=(key,tested,p,u); first=0: i wins ties. Event simulation."""
    ev=[]
    for w,(a,t,p,u) in enumerate((i,j)):
        o=(w!=first)
        if not t: ev.append((a,o,0,w,u,1))
        elif p<=a: ev.append((a,o,0,w,1+p,1))
        else: ev+= [(a,o,0,w,1,0),(p,o,1,w,p,1)]
    d=0;done=[0,0]
    for _,_,_,w,x,c in sorted(ev):
        if not done[1-w]: d+=x          # work on w before the other job is completed
        done[w]|=c
    return d
def cls(rnd,delta,eps):
    """random class: jobs (u,p) with uniform law, lower limit l, key, tested?"""
    while 1:
        B=rnd.random()<.3; l=8. if B else rnd.choice((R,2.366,rnd.uniform(R,7.9))); N=rnd.randint(2,7); J=[]
        for _ in range(N):
            u=rnd.uniform(8,30) if B else min(l+eps*rnd.random(),7.9999)
            J.append((min(u,rnd.choice((0.,0.,u,u,u-1,rnd.uniform(0,u)))),u))
        h=lambda z:sum(max(z-p,0) for p,_ in J)/N
        tgt=1+rnd.choice((-1,1,0))*delta
        if h(l)>tgt:
            lo,hi=0.,l
            for _ in range(60):
                m=(lo+hi)/2
                if h(m)<tgt: lo=m
                else: hi=m
            if hi>=1: return J,l,hi,True
        elif h(l)<=1+delta: return J,l,l,B
def rate_sim(u,p,eps,k,rng):
    """cost of RATE (all u >= R) and OPT for one random choice of samples and tie order"""
    n=len(u);tie=rng.permutation(n);c=np.where(u>=8,-1,((u-R)/eps).astype(int));K=[];T=[];W=[];C=[]
    def add(key,ids,seq,work,done): K.append(np.broadcast_to(key,ids.shape).astype(float));T.append(tie[ids]*2+seq);W.append(work);C.append(np.full(len(ids),done))
    ns=0
    for q in np.unique(c):
        ids=rng.permutation(np.nonzero(c==q)[0]);s,o=ids[:k],ids[k:];l=8. if q<0 else R+q*eps;ns+=len(s)
        add(-1,s,0,np.ones(len(s)),0);add(p[s],s,1,p[s],1)
        v=np.sort(p[s])
        if np.maximum(l-v,0).mean()>1:
            m=np.arange(1,len(v)+1);z=(len(v)+np.cumsum(v))/m;a=z[np.nonzero(z<=np.append(v[1:],np.inf))[0][0]]
        elif q<0: a=8.
        else: add(l,o,0,u[o],1);continue
        S=p[o]<=a;add(a,o[S],0,1+p[o[S]],1);add(a,o[~S],0,np.ones((~S).sum()),0);add(p[o[~S]],o[~S],1,p[o[~S]],1)
    K,T,W,C=map(np.concatenate,(K,T,W,C));r=np.lexsort((T,K));alg=np.cumsum(W[r])[C[r]>0].sum()
    m=np.sort(np.minimum(1+p,u));return alg,(m*np.arange(n,0,-1)).sum(),ns
def inc(u,p):
    """schedule of INC for u >= rho0: list of (time, job, completes?)"""
    n=len(u);ev=[];D=[];b=0
    for j in sorted(range(n),key=lambda j:u[j]):
        if p[j]<=RHO-1: ev.append((1+p[j],j,1));continue
        b+=1
        if b<=(1-u[j]/PHI**2)*n+.5: ev.append((1+p[j],j,1))
        else: ev.append((1,j,0));D.append(j)
    return ev+[(p[j],j,1) for j in sorted(D,key=lambda j:p[j])]
if __name__=="__main__":
    rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1);t0=time.time();cnt=0;w=-9;w0=0
    while time.time()-t0<20:
        delta=rnd.choice((1/16,.01,1e-9));eps=rnd.choice((.3,.05,1e-9))
        A=cls(rnd,delta,eps);B=A if rnd.random()<.3 else cls(rnd,delta,eps)
        N=len(A[0])*len(B[0]);eo=sum(min(1+p,u,1+q,v) for p,u in A[0] for q,v in B[0])/N
        for f in (0,1):
            ed=0
            for p,u in A[0]:
                for q,v in B[0]:
                    d=dpair((A[2],A[3],p,u),(B[2],B[3],q,v),f); ed+=d/N
                    assert max(1,min(p,q))-1e-9<=d<=max(10,2+min(p,q))+1e-9
            cnt+=1;ex=ed-R*eo-5.3*delta-eps; w=max(w,ex)
            if delta<1e-6 and eps<1e-6: w0=max(w0,ed/eo)
            assert ex<=1e-9,(A,B,ed,eo)
    print("Lemma 10: pairs",cnt,"largest excess over the bound",round(w,5),"largest ratio with exact keys",round(w0,5),"R",round(R,5))
    for _ in range(20000):
        n=rnd.randint(2,7);u=[rnd.choice((rnd.uniform(RHO,2.7),rnd.uniform(RHO,40))) for _ in range(n)];p=[rnd.choice((0,x,rnd.uniform(0,x),x-1)) for x in u];ev=inc(u,p)
        m=[min(1+a,b) for a,b in zip(p,u)]
        for i in range(n):
            for j in range(i):
                d=0;done=set()
                for x,q,c in ev:
                    if q in(i,j) and not done: d+=x
                    if q in(i,j) and c: done.add(q)
                assert d<=min(m[i],m[j])+4+1e-9
    print("INC pair bound min m + 4: ok")
    rng=np.random.default_rng(1);n=400000;z=(3+math.sqrt(3))/2;eps=.1;k=300;kap=1+math.ceil((8-R)/eps)
    U=rng.uniform(R,12,n)
    inst={"one limit z, p in {0,z}":(np.full(n,z),np.where(rng.random(n)<1/z,0,z)),"limits in [R,12], p in {0,u}":(U,np.where(rng.random(n)<1/U,0,U)),
     "limits in [R,12], p uniform":(U,U*rng.random(n)),"huge limits, p in {0,1e6}":(np.full(n,1e6),np.where(rng.random(n)<.12,0,1e6)),"p=u":(U,U),"p=0":(U,0*U)}
    for name,(u,p) in inst.items():
        x=[rate_sim(u,p,eps,k,rng) for _ in range(5)];r=np.mean([a/o for a,o,_ in x])
        lam=min(5.3*d+eps+40*math.exp(-k*d*d/17)+20*kap*k/n for d in np.linspace(.001,1/16,60))
        print(f"RATE n={n} {name}: ratio {r:.4f}, sample share {x[0][2]/n:.4f}, proved bound {R+lam:.2f}");assert r<=R+lam
    best=min((20*(math.ceil((8-R)/e)+1)*math.ceil(17*x/dl**2)/(1.7453-R-5.3*dl-e-40*math.exp(-x)),dl,e,x) for dl in np.arange(.002,.02,.0005) for e in np.arange(.005,.1,.005) for x in np.arange(7,13,.5) if 1.7453-R-5.3*dl-e-40*math.exp(-x)>0)
    print("proved bound below 1.7453 from n = %.2e (delta %.4f, eps %.3f, x %.1f)"%best)
    for v,s in ((RHO,"rho0"),(1.7453,"1.7453"),(1.65,"1.65")):
        lo,hi=1.,100.          # n = e^y, (y e^-y)^(1/4) <= (v-R)/50
        for _ in range(80):
            y=(lo+hi)/2
            if (y*math.exp(-y))**.25>(v-R)/50: lo=y
            else: hi=y
        print("R + 50 (ln n/n)^(1/4) <=",s,"from n = %.1e"%math.exp(hi))
