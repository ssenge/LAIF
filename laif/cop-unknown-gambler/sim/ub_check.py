# Rigorous upper bound for sup over all p in (0,1] and over la in [la1,la2] of the average cost of a random plan (Theorem 4), interval arithmetic (mpmath.iv).
# Shares, weights and la are exact decimals. la: C is linear in la on [la1,la2] if 1/2 is not inside, so end points suffice. p: adaptive cells.
import sys,json
from mpmath import iv,mpf
iv.dps=20
def load(f):
    c=json.load(open(f)); X=lambda x:iv.mpf(repr(x)); pl=[]
    for q in c['plan']:
        gr,ws,t=q['design']; R=len(ws); cum=[[(X(f),sum(ds[:j+1])) for f,ds in gr] for j in range(R)]; rd=[[(X(f),ds[j]) for f,ds in gr] for j in range(R)]
        ph=t[0]; tg=[(X(ph),t[1])]+([(1-X(ph),0)] if ph<1 else [])
        assert abs(sum(f for f,_ in gr)-1)<1e-9 and min(f for f,_ in gr)>=0
        pl.append((X(q['mu']),cum,rd,ws,tg,t[2]))
    s=sum(float(q['mu']) for q in c['plan']); assert abs(s-1)<1e-9; return [X(l) for l in c['lams']],pl,c
def tj(l,gr,w):
    z=iv.mpf(0); p0=z
    for f,d in gr:
        if d>0: z+=f*(d+1)
        else: p0+=f
    m=l if l.b<=0.5 else 1-l
    return 2*(1-l)+l*z+(p0*m if w else 0)
vis=lambda gr,w:2 if w or not any(d==0 for _,d in gr) else 1
def up(gr,p1,p2):   # upper bound of (E(1-p)^D)^(1/p) on [p1,p2]
    a=sum((-f*d+f*(d*(d-1))*iv.mpf(p2)/2 for f,d in gr),iv.mpf(0)); best=a.b
    if p1>0:
        m=sum((f*(1-iv.mpf(p1))**d for f,d in gr),iv.mpf(0)); best=min(best,(iv.log(m)/iv.mpf(p2)).b)
    return iv.mpf(iv.exp(iv.mpf(min(best,mpf(0)))).b)
def total(pl,l,f):
    C=iv.mpf(0)
    for mu,cum,rd,ws,tg,tw in pl:
        s0=iv.mpf(1); c=iv.mpf(0); M=0
        for j in range(len(ws)):
            M+=vis(rd[j],ws[j]); s1=f(cum[j],M); c+=tj(l,rd[j],ws[j])*(s0+s1)/2; s0=s1
        r=f(tg,vis(tg,tw))
        if r.b>=1: return mpf("inf")
        C+=mu*(c+s0*tj(l,tg,tw)*(1+r)/(2*(1-r)))
    return C.b
if __name__=='__main__':
    for fn in sys.argv[1:]:
        lams,pl,c=load(fn); target=mpf(str(round(c['value']+0.0015,4))); worst=mpf(0); cells=0; ok=True
        for l in lams:
            worst=max(worst,total(pl,l,lambda g,M:iv.exp(iv.mpf(-M))))
            st=[(mpf(i)/64,mpf(i+1)/64) for i in range(64)]
            while st:
                a,b=st.pop(); cells+=1; v=total(pl,l,lambda g,M:up(g,a,b))
                if v<=target: worst=max(worst,v)
                elif b-a<mpf(2)**-40: ok=False; print('FAIL near',a,v); break
                else: m=(a+b)/2; st+=[(a,m),(m,b)]
        print(fn,'la',c['lams'],'search value',round(c['value'],5),'CERTIFIED' if ok else 'NOT certified','sup <=',float(worst)+1e-12,'cells',cells,flush=True)
