"""Exact (rational) dynamic equilibria on small networks: cumulative arrivals are ordered as stated in README.md.
Blocks: ('F',P,[(nu,tau,Q),...]) is P || e_i*Q_i; ('B',P,(nu,tau,Q)) is P || Q*e, a block of the known class. Links are (capacity, transit time).
Usage: check.py [seconds] [seed]"""
import random, sys, time
from fractions import Fraction as Fr
INF=float('inf')
def caps(links,d):
    A=sum(c for c,t in links if d>t); return A,A+sum(c for c,t in links if d==t)
def fork(b,infl):
    """infl: [(start,rate)], last rate forever. returns inflow of next block (time,rate) and breakpoints (th,l_t)."""
    _,P,br=b; th=infl[0][0]; ph=[th+e[1] for e in br]
    T=min([th+t for c,t in P]+[ph[i]+t for i,e in enumerate(br) for c,t in e[2]])
    j=0; out=[]; tr=[]; 
    for _ in range(4000):
        while j+1<len(infl) and infl[j+1][0]<=th: j+=1
        f=infl[j][1]; D=T-th
        A,B=caps(P,D); ab=[]; lo,hi=A,B
        for i,(nu,ta,Q) in enumerate(br):
            a,bb=caps(Q,T-ph[i]); m=sorted((a,nu,bb))[1]; q=ph[i]>th+ta; assert ph[i]>=th+ta
            ab.append((a,m,q)); lo+=m if q else a; hi+=m
        lam=Fr(f)/lo if lo>f else Fr(1) if f<=hi else Fr(f)/hi
        sl=[]
        for (a,m,q),(nu,ta,Q) in zip(ab,br):
            x=(m if q or lam>1 else a)*lam
            sl.append(x/nu if q else max(Fr(1),x/nu))
        out.append((T,Fr(f)/lam)); tr.append((th,T,list(ph)))
        # next event
        dt=infl[j+1][0]-th if j+1<len(infl) else INF
        def ev(gap,rate):       # gap closes to 0 at rate
            nonlocal dt
            if gap!=0 and rate!=0 and -gap/rate>0: dt=min(dt,-gap/rate)
        for c,t in P: ev(D-t,lam-1)
        for i,(nu,ta,Q) in enumerate(br):
            ev(ph[i]-th-ta,sl[i]-1)
            for c,t in Q: ev(T-ph[i]-t,lam-sl[i])
        if dt==INF: break
        th+=dt; T+=dt*lam; ph=[p+dt*s for p,s in zip(ph,sl)]
    else: raise RuntimeError('phases')
    return clean(out),tr
def bpa(b,infl):
    _,P,(nu,ta,Q)=b; th=infl[0][0]; ph=th+min(t for c,t in Q); T=min([th+t for c,t in P]+[ph+ta]); j=0; out=[]; tr=[]
    for _ in range(4000):
        while j+1<len(infl) and infl[j+1][0]<=th: j+=1
        f=infl[j][1]; A,B=caps(P,T-th); a,bb=caps(Q,ph-th); s=T-ph-ta
        l,h=(nu,nu) if s>0 else (min(nu,a),min(nu,bb)) if s==0 else (0,0)
        lo=A+l; hi=B+h
        lam=Fr(f)/lo if lo>f else Fr(1) if f<=hi else Fr(f)/hi
        inv=lambda x: Fr(x)/a if x<a else Fr(1) if x<=bb else Fr(x)/bb
        if s>0: r=inv(nu*lam)
        elif s<0: r=inv(0)
        else:
            XQ=(a if lam<=1 else bb)*lam
            r=(Fr(1) if a==0 and lam<1 else lam) if XQ<=nu*lam else inv(nu*lam)
        out.append((T,Fr(f)/lam)); tr.append((th,T,[ph]))
        dt=infl[j+1][0]-th if j+1<len(infl) else INF
        def ev(gap,rate):
            nonlocal dt
            if gap!=0 and rate!=0 and -gap/rate>0: dt=min(dt,-gap/rate)
        for c,t in P: ev(T-th-t,lam-1)
        for c,t in Q: ev(ph-th-t,r-1)
        ev(s,lam-r)
        if dt==INF: break
        th+=dt; T+=dt*lam; ph+=dt*r
    else: raise RuntimeError('phases')
    return clean(out),tr
def clean(o):
    r=[]
    for t,y in o:
        if r and r[-1][0]==t: r.pop()
        if not r or r[-1][1]!=y: r.append((t,y))
    return r
def run(chain,infl):
    for b in chain: infl=(fork if b[0]=='F' else bpa)(b,infl)[0]
    return infl
def cum(o,t):
    s=Fr(0)
    for i,(a,y) in enumerate(o):
        if t<=a: break
        e=o[i+1][0] if i+1<len(o) else t
        s+=(min(e,t)-a)*y
    return s
def rate(o,t):
    y=0
    for a,z in o:
        if a<=t: y=z
    return y
def minG(slow,fast):
    ts=sorted({t for t,_ in slow+fast}); ts.append(ts[-1]+1000)
    return min(cum(fast,t)-cum(slow,t) for t in ts)
def ordered(o1,o2): # o1<=o2 pointwise
    return all(rate(o1,t)<=rate(o2,t) for t,_ in o1+o2)
R=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
C=[1,2,3,4,5,6,8,10]; Tt=[0,0,1,2,3,4,5,7]
def L(lo,hi): return [(Fr(R.choice(C)),Fr(R.choice(Tt))) for _ in range(R.randint(lo,hi))]
def br(): return (Fr(R.choice(C)),Fr(R.choice([0,0,1,2])),L(2,3))
def rf(n,mono):
    y=[Fr(R.randint(1,24)) for _ in range(n)]
    if mono: y.sort()
    t=[Fr(0)]
    for _ in range(n-1): t.append(t[-1]+Fr(R.randint(1,8),R.choice([1,1,2])))
    return list(zip(t,y))
def below(g): # arbitrary f<=g
    ts=sorted({t for t,_ in g}|{Fr(R.randint(1,20)) for _ in range(2)})
    return [(t,Fr(R.randint(1,int(rate(g,t))))) for t in ts]
def const2():
    w,u=sorted(R.sample(range(1,30),2)); return [(Fr(0),Fr(w))],[(Fr(0),Fr(u))]
def main(sec):
    st={}; t0=time.time()
    def rec(k,chain,s,f,claim=True):
        m=minG(run(chain,s),run(chain,f)); z=st.setdefault(k,[0,0]); z[0]+=1; z[1]+=m<0
        assert m>=0 or not claim,(k,m,chain,s,f)
    while time.time()-t0<sec:
        B1=('F',L(1,2),[br()]); s,f=const2(); rec('Theorem 1, constant inflows',[B1],s,f)
        g=rf(R.randint(2,4),True); rec('Theorem 1, varying inflows',[B1],below(g),g)
        B2=('F',L(0,2),[br() for _ in range(R.choice([2,2,3]))]); u=Fr(sum(e[0] for e in B2[2])+R.choice([0,0,1,5]))
        rec('Theorem 2',[B2],below([(Fr(0),u)]),[(Fr(0),u)])
        pre=[('B',L(0,2),br()) if R.random()<.6 else ('F',L(1,3),[]) for _ in range(R.randint(1,2))]
        s,f=const2(); o1,o2=run(pre,s),run(pre,f)
        assert ordered(o1,o2) and all(a[1]<=b[1] for a,b in zip(o2,o2[1:])),(pre,s,f)   # the cited theorem
        rec('Corollary 1',pre+[B1]+[('F',L(1,3),[]) for _ in range(R.randint(0,2))],s,f)
        a,c=rf(3,False),rf(3,False)
        if minG(a,c)>=0: rec('Lemma 4',[('F',L(1,3),[])],a,c); rec('control: only cumulatively ordered inflows',[B1],a,c,False)
    for k,z in st.items(): print(k+':',z[0],'pairs,',z[1],'out of order')
    print('ok')
main(float(sys.argv[1]) if len(sys.argv)>1 else 30)
