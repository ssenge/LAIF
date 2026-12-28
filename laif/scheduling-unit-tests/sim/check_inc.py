"""Brute force test of algorithm INC (no use of the proof): simulate the schedule, compare with rho0*OPT.
(a) exhaustive over grids for n<=5; (b) random structured instances and hill climbing for n up to 60."""
import itertools, math, random, sys, time
phi=(1+5**.5)/2; r=(1+math.sqrt(3+2*5**.5))/2; w=r-1
def alg(jobs):
    """jobs: list of (u,p) ; ties in u are broken by the list order (adversary)"""
    t=0.;c=0.
    for u,p in sorted((j for j in jobs if j[0]<r-1e-12),key=lambda j:j[0]): t+=u;c+=t
    R=sorted((j for j in jobs if j[0]>=r-1e-12),key=lambda j:j[0]); n=len(R); i=0; late=[]
    for u,p in R:
        t+=1
        if p<=w+1e-12: t+=p;c+=t;continue
        i+=1
        if i<=(1-u/phi**2)*n+.5+1e-12: t+=p;c+=t
        else: late.append(p)
    for p in sorted(late): t+=p;c+=t
    return c
def opt(jobs):
    t=c=0.
    for m in sorted(min(1+p,u) for u,p in jobs): t+=m;c+=t
    return c
def ratio(J): return alg(J)/opt(J)
if __name__=="__main__":
    t0=time.time(); eps=1e-9; best={}
    U=[1.,1.5,r-1e-9,r,1.95,2.1,2.3,2.618,3.]
    def ps(u): return sorted({0.,min(w,u),min(w+eps,u),max(u-1,0),u,min(1.5,u)})
    T=[(u,p) for u in U for p in ps(u)]; T3=[(u,p) for u in (r,2.1,2.4,3.) for p in ps(u)]; T5=[(u,p) for u in (r,2.2) for p in (0.,w,w+eps,u)]
    for n,A in ((1,T),(2,T),(3,T3),(4,T5),(5,T5),(6,T5)):
        b=(0,)
        for J in itertools.product(A,repeat=n):   # list order = tie order
            if any(J[i][0]>J[i+1][0] for i in range(n-1)): continue
            q=ratio(J)
            if q>b[0]: b=(q,J)
        print(n,round(b[0],5),b[1],flush=True); assert b[0]<=r+1e-9
    rnd=random.Random(1); W=(0,)
    while time.time()-t0<50:
        n=rnd.choice((7,10,15,25,40,60)); k=rnd.randint(2,5); J=[]
        vals=[]
        for _ in range(k):
            u=rnd.choice((r,r,rnd.uniform(r,2.7),rnd.uniform(r,4))); vals.append((u,rnd.choice((0.,w,w+eps,u-1,u,u,rnd.uniform(0,u)))))
        cnt=[rnd.random()**2 for _ in vals]; s=sum(cnt)
        for v,c in zip(vals,cnt): J+=[v]*round(c/s*n)
        if not J: continue
        J.sort(key=lambda j:(j[0],-j[1])); q=ratio(J)
        for _ in range(60):
            K=list(J); i=rnd.randrange(len(K)); m=rnd.random()
            if m<.5: K[i]=K[rnd.randrange(len(K))]
            elif m<.8:
                u=rnd.choice((r,rnd.uniform(r,3),K[i][0])); K[i]=(u,rnd.choice((0.,w,w+eps,u-1,u)))
            else: K[i]=(K[i][0],rnd.uniform(0,K[i][0]))
            K.sort(key=lambda j:(j[0],-j[1])); q2=ratio(K)
            if q2>=q: J,q=K,q2
        if q>W[0]: W=(q,len(J)); print("hill",W,flush=True); assert q<=r+1e-9
    for n in (50,200,1000,5000):
        b=0
        for x in range(int(.55*n),int(.7*n)): b=max(b,ratio([(r,r)]*x+[(r,0.)]*(n-x)))
        print("family",n,b); assert b<=r+1e-9
    print("rho0",r,"ok")
