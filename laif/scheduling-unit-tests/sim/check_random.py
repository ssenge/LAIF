"""Checks for section 4 (independent jobs with known laws; pair lemma). Exact rational simulation, no use of the integral formulas in the simulation."""
from fractions import Fraction as Q
import itertools, random, math, time
RR=(27+6*math.sqrt(3))/23
def h(z,law): return sum(w*max(z-p,0) for p,w in law)
def key(u,law):
    """(alpha, tested): alpha = root of h(z) = 1 if below u, else (u, untested)"""
    if h(u,law)<=1: return u,False
    pts=sorted({Q(0),u}|{p for p,_ in law})
    for a,b in zip(pts,pts[1:]):
        fa,fb=h(a,law),h(b,law)
        if fa<1<=fb: return a+(b-a)*(1-fa)/(fb-fa),True
def sched(jobs,keys,ps):
    """simulate: events sorted by key; a job completed at its test key runs directly after the test. Returns completion times."""
    ev=[]
    for i,((a,t),p) in enumerate(zip(keys,ps)):
        if not t: ev.append((a,i,0,a,True))
        elif p<=a: ev.append((a,i,0,1+p,True))
        else: ev.append((a,i,0,Q(1),False)); ev.append((p,i,1,p,True))
    t=0;C=[0]*len(ps)
    for k,i,_,d,done in sorted(ev,key=lambda e:(e[0],e[1],e[2])):
        t+=d
        if done: C[i]=t
    return C
def surv(u,law,k):   # breakpoints of Z and m
    a,t=k
    Z=[(a,Q(1))] if not t else [(a,sum(w for p,w in law if p<=a))]+[(p,w) for p,w in law if p>a]
    return Z,[(min(1+p,u),w) for p,w in law]
def emin(X,Y): return sum(a*b*min(x,y) for x,a in X for y,b in Y)
def rlaw(rnd):
    u=Q(rnd.choice((rnd.randint(1,60),rnd.randint(16,40))),rnd.choice((10,10,7))); k=rnd.randint(1,3)
    ps=sorted({rnd.choice((Q(0),u,u,u*Q(rnd.randint(0,12),12),max(u-1,Q(0)))) for _ in range(k)}); w=[rnd.randint(1,12) for _ in ps]
    return u,[(p,Q(x,sum(w))) for p,x in zip(ps,w)]
if __name__=="__main__":
    assert abs(max(a**3/(a*a+(a-1)**3) for a in [1+i/10000 for i in range(60000)])-RR)<1e-7
    rnd=random.Random(3);t0=time.time();c=0;worst=0;worst2=0
    while time.time()-t0<40:
        J=[rlaw(rnd) for _ in range(rnd.choice((2,2,3)))]; K=[key(*j) for j in J]; S=[surv(*j,k) for j,k in zip(J,K)]
        ealg=eopt=Q(0)
        for out in itertools.product(*[l for _,l in J]):
            w=math.prod((x[1] for x in out),start=Q(1)); ps=[x[0] for x in out]
            ealg+=w*sum(sched(J,K,ps)); ms=sorted(min(1+p,u) for p,(u,_) in zip(ps,J)); eopt+=w*sum(m*(len(ms)-i) for i,m in enumerate(ms))
        pred=sum(sum(z*w for z,w in s[0]) for s in S)+sum(emin(S[i][0],S[j][0]) for i in range(len(J)) for j in range(i))
        assert pred==ealg                                     # cost formula E d = E min(Z_i, Z_j), own work = E Z
        for i in range(len(J)):
            for j in range(i+1):
                r=float(emin(S[i][0],S[j][0])/emin(S[i][1],S[j][1])) if emin(S[i][1],S[j][1]) else 0; worst=max(worst,r); assert r<=RR+1e-12
        worst2=max(worst2,float(ealg/eopt)); c+=1
    a=Q(2366,1000); law=[(Q(0),1/a),(a,1-1/a)]; Z,m=surv(a,law,key(a,law)); print("extremal",float(emin(Z,Z)/emin(m,m)),RR)
    print("instances",c,"worst pair ratio",worst,"worst E ALG/E OPT",worst2,"ok")
