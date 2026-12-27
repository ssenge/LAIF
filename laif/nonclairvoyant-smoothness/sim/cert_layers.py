"""Check of the layer certificate of PROOFS.md on exact (Fraction) runs of MRC_R.
Own simulator written from Algorithm 1; the schedule, N, D are exact; only V, c, theta are floats.
Checks: (i) int v dD = 0 and sum over layers J_s ds = cost - c OPT - K* eta; (ii) every J_s <= 0;
(iii) every element bound (E); (iv) v changes only at D=0; (v) cost agrees with the float port mrcf.py."""
import sys, random, itertools, time
from fractions import Fraction as F
sys.path.insert(0,'.'); import mrcf
def run(p,R):
    n=len(p); e=[F(0)]*n; done=[False]*n; D=F(0); cost=F(0); l=F(0); segs=[]
    while not all(done):
        unf=[i for i in range(n) if not done[i]]; N=len(unf); j=unf[0]
        nl=sum(q>l for q in p); gc=1+sum(x>e[j] for x in e)
        if N==1: a=F(1); b=F(0); cand=[p[j]-e[j]]+[q-e[j] for i,q in enumerate(p) if done[i] and q>e[j]]
        else:
            gr=1+sum(e[i]>l for i in range(n) if i!=j)+F(N,2)
            if D<0 or gc>=F(N)/R: a=F(1)
            else: a=(gr-F(N)/R)/(gr-gc)
            b=(1-a)/(N-1); cand=[(p[j]-e[j])/a]
            if a==1 and D<0 and N-R*gc>0: cand.append(-D/(N-R*gc))
            cand+=[(q-e[j])/a for i,q in enumerate(p) if done[i] and q>e[j]]
            if b>0: cand+=[(p[i]-l)/b for i in unf[1:]]+[(q-l)/b for i,q in enumerate(p) if done[i] and q>l]
        dt=min(cand)
        rate=N-R*(gc if N==1 or a==1 else a*gc+(1-a)*gr)
        D1=D+rate*dt; assert D1<=0
        segs.append(dict(N=N,nl=nl,l0=l,l1=l+b*dt,e0=e[j],e1=e[j]+a*dt,D0=D,D1=D1))
        cost+=N*dt; D=D1
        e[j]+=a*dt; l+=b*dt
        for i in unf[1:]: e[i]=l
        for i in unf:
            if e[i]==p[i]: done[i]=True
    return cost,segs
class Par:
    def __init__(s,R):
        s.R=R; r=float(R); s.c=r*(1-(1-(r+2)/r**2)**(r/(r+2))); s.th=(2-s.c)/(r-2); s.xf=1/(r+1); s.K=s.th+1
    def V(s,x):
        r=float(s.R); return 1/r if x>=s.xf else (1+s.th)*(1+(r+2)*x/(r-2))**(-2/(r+2))-1
def check(p,P):
    R=P.R; r_=float(R); cost,segs=run(p,R); n=len(p)
    last=max([-1]+[i for i,s in enumerate(segs) if s['D1']==0])   # after segment 'last' D<0
    vD=0.; pv=None
    for i,s in enumerate(segs):
        x=1-F(s['N'],s['nl']+1)
        s['v']=P.V(float(x)) if i<=last else 0.0
        if i>last: assert x*(R+1)>1
        if x*(R+1)<=1: assert s['D0']==0==s['D1']
        if pv is not None and abs(pv-s['v'])>1e-15: assert s['D0']==0,(p,'v changes at D<0')
        pv=s['v']; vD+=s['v']*float(s['D1']-s['D0'])
    assert abs(vD)<1e-9*(1+float(cost))
    bp=sorted({F(0)}|set(p)|{s[k] for s in segs for k in('l0','l1','e0','e1')}); tot=0.; worst=-9e9; we=-9e9
    for lo,hi in zip(bp,bp[1:]):
        s0=(lo+hi)/2; a=sum(q>s0 for q in p)
        if a==0: continue
        eta=sum(p[i]>s0>p[k] for i in range(n) for k in range(i+1,n)); J=-P.c*a*(a+1)/2-P.K*eta; r=0
        for s in segs:                                   # chronological
            if s['e0']<s0<s['e1']:
                r+=1; N=s['N']; J+=N*(1+s['v'])-r_*s['v']*r
                w=N-(a-r+1); assert w>=0
                E=s['v']*(N-r_*r)-P.th*w; x=r/(a+1); we=max(we,E-(a+1)*P.V(x)*max(0,1-(1+r_)*x))
            if s['l0']<s0<s['l1']:
                u=s['N']-1; assert r==a-u; J+=u*(u+1)*(1+s['v'])-r_*s['v']*(a*(a+1)-r*(r+1))/2; r=a
        assert r==a; tot+=J*float(hi-lo); worst=max(worst,J/a**2)
    ps=sorted(p); opt=sum((n-i)*q for i,q in enumerate(ps)); et=sum(max(0,p[i]-p[k]) for i in range(n) for k in range(i+1,n))
    val=float(cost)-P.c*float(opt)-P.K*float(et)
    assert abs(val-tot)<1e-8*(1+float(cost)),(p,val,tot)
    assert abs(mrcf.run([float(q) for q in p],r_)-float(cost))<1e-6*float(cost)
    return worst,we,val/float(opt)
if __name__=="__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1); T=float(sys.argv[2]) if len(sys.argv)>2 else 50
    Rs=[F(201,100),F(21,10),F(5,2),F(3),F(4),F(6),F(15)]
    for R in Rs:
        P=Par(R); t0=time.time(); cnt=0; m=[-9e9]*3; passlate=0
        while time.time()-t0<T/len(Rs):
            n=random.randint(1,14); k=random.randint(0,4)
            if k==0: p=[random.randint(1,9) for _ in range(n)]
            elif k==1: p=[random.choice((1,2,30)) for _ in range(n)]
            elif k==2: p=[random.randint(1,40)]+[random.choice((3,4,5)) for _ in range(n)]
            elif k==3: p=sorted(random.randint(1,30) for _ in range(n)); i=random.randrange(n); p.insert(0,p.pop(i))
            else: p=[random.randint(1,3)*2**random.randint(0,6) for _ in range(n)]
            z=check([F(q) for q in p],P); m=[max(x,y) for x,y in zip(m,z)]; cnt+=1
        print('R',float(R),'instances',cnt,'max J_s/a^2 %.3e  max elem excess %.3e  max (cost-cOPT-K eta)/OPT %.3e'%tuple(m),flush=True)
