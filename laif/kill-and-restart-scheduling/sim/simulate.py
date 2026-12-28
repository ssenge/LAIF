"""Independent simulations in the true model (floating point).
1. The adversary of PROOF5.md plays against several algorithms; the final ratio must exceed c = 5 - 4 eta.
2. Algorithm S_L (UPPER.md) on adversarial and random weighted instances; the ratio must stay below 5.31."""
import math, random, sys
import numpy as np
rng=random.Random(3)
def opt(p,w=None):
    w=[1]*len(p) if w is None else w
    t=tot=0.
    for r,pp,ww in sorted((a/b,a,b) for a,b in zip(p,w)): t+=pp;tot+=ww*t
    return tot
# ---------- 1. adversary of Theorem A ----------
class Adv:
    def __init__(s,eta):
        s.eta=eta;s.c=5-4*eta;s.U1=int(18/eta)+1;s.a={s.U1:1.5-eta/4};U=s.U1
        while s.a[U]<1+s.c/2: U+=1;s.a[U]=s.a[U-1]+eta/U
        s.n=U
    def Z(s,A,un,fi):                      # un, fi numpy arrays
        U=len(un);a=s.a[U];th=s.c*(1-1/(2*a-2+2*s.eta))
        cuts=np.unique(np.concatenate(([0.],un,fi)));lo=cuts[:-1];d=np.diff(cuts)
        N=U-np.searchsorted(np.sort(un),lo,side='right');F=len(fi)-np.searchsorted(np.sort(fi),lo,side='right') if len(fi) else 0*N
        return A+np.dot(d,-s.c*(N+F)*(N+F+1)/2+a*N*N-N*U+5*N-th*(U-N)*F), A+np.dot(d,-s.c*(N+F)*(N+F+1)/2+N*(N+1)/2)
def play(eta,alg):
    adv=Adv(eta);n=adv.n;lev={j:1. for j in range(n)};fin={};t=0.;A=0.;C=0.;steps=0
    choose=alg(n)
    while True:
        U=len(lev);un=np.array(list(lev.values()));fi=np.array(list(fin.values()))
        z,stop=adv.Z(A,un,fi)
        if stop>0 or U==adv.U1:
            assert z>0 or stop>0
            order=sorted(lev,key=lambda j:lev[j])   # best possible continuation for the algorithm
            for j in order: t+=lev[j];C+=t;fin[j]=lev[j]
            return C/opt(list(fin.values())),n,adv.c,steps
        j,x=choose(lev);steps+=1
        if x<=lev[j]: t+=x;A+=U*x;continue
        y=lev[j];rest=np.array([v for i,v in lev.items() if i!=j])
        z2,_=adv.Z(A+U*y,rest,np.append(fi,y))
        if z2>0: t+=y;A+=U*y;C+=t;fin[j]=y;del lev[j]
        else: t+=x;A+=U*x;lev[j]=x
def bscale(b):
    def mk(n): return lambda lev:(lambda j:(j,b*lev[j]))(min(lev,key=lambda i:(lev[i],i)))
    return mk
def stag(L):
    def mk(n):
        st={'s':0.}
        def ch(lev):
            j=min(lev,key=lambda i:(lev[i],i)); st['s']=max(st['s'],math.log(max(lev.values())))+L/len(lev); return j,math.exp(st['s'])
        return ch
    return mk
def rnd(n):
    def ch(lev):
        j=min(lev,key=lambda i:lev[i]) if rng.random()<.7 else rng.choice(list(lev)); return j,lev[j]*(1+3*rng.random())
    return ch
# ---------- 2. algorithm S_L ----------
def runS(n,w,L,decide):
    """decide(j,Y,Z,state) -> p or None (fail). Finite start: levels as after an infinite past at scale 0."""
    W=sum(w);q=[];s=0.;pos=0.
    for j in range(n): q.append([j,w[j],[(w[j],pos*L/W-L,L/W)]]);pos+=w[j]    # pieces (mass, log-level at start, slope)
    t=W/L*1.0;C={};p={}                                                          # time spent before scale 0: int U e^s/L ds
    lvl=lambda pc:sum(math.exp(a)*(math.expm1(b*m)/b if b else m) for m,a,b in pc)
    while len(C)<n:
        j,m,pc=q.pop(0);W=sum(x[1] for x in q)+m
        if j<0: continue
        Y=lvl(pc);new=[(m,s,L/W)];Z=lvl(new);r=decide(j,Y,Z,dict(W=W,s=s,q=q,m=m))
        if r is None: t+=Z;q.append([j,m,new]);s+=L*m/W;continue
        t+=r;C[j]=t;p[j]=r
        lo,hi=0.,m
        def f(mu):
            g=lvl([(mu,s,L/W)]);k=mu
            for a,b,c in pc:
                cut=min(k,a);g+=lvl([(a-cut,b+c*cut,c)]);k-=cut
            return g
        for _ in range(50):
            mid=(lo+hi)/2
            if f(mid)<r: lo=mid
            else: hi=mid
        if hi>1e-9*m: q.append([-1,hi,[(hi,s,L/W)]]);s+=L*hi/W
    return sum(w[j]*C[j] for j in C)/opt([p[j] for j in range(n)],w)
def bursts(tau,rho,rounds,n):      # finish everything down to a fraction rho whenever the scale has grown by tau
    st=dict(next=6.,k=0,goal=None)
    def dec(j,Y,Z,S):
        if st['goal'] is None and S['s']>=st['next']:
            st['k']+=1;st['goal']=0 if st['k']>rounds else rho*S['W'];st['next']+=tau
        if st['goal'] is not None:
            if S['W']>st['goal']+1e-9: return Y*(1+1e-12)
            st['goal']=None
        return None
    return dec
if __name__=="__main__":
    for eta in (.5,.45):
        for nm,al in (('b=3',bscale(3.)),('b=2',bscale(2.)),('S_1.65',stag(1.65)),('S_2',stag(2.)),('S_1.2',stag(1.2)),('random',rnd)):
            r,n,c,st=play(eta,al);print(f"adversary eta={eta} c={c:.2f} n={n} vs {nm}: ratio {r:.4f} probes {st}",flush=True);assert r>c
    worst=0
    for n,rd in ((60,1),(150,4),(300,6)):
        for tau in (1.2,1.4,1.6):
            for rho in (.4,.5,.6):
                worst=max(worst,runS(n,[1.]*n,1.65,bursts(tau,rho,rd,n)))
    print("S_1.65, burst instances: worst ratio",worst);assert worst<5.31
    w2=0
    for _ in range(400):
        n=rng.randint(2,25);w=[rng.choice([1.,1.,5.,.1,40.])*rng.random()+.01 for _ in range(n)];P=[ww*math.exp(rng.uniform(0,rng.choice([.5,3,8]))) for ww in w]
        w2=max(w2,runS(n,w,1.65,lambda j,Y,Z,S:P[j] if P[j]<=Z else None))
    print("S_1.65, random weighted instances: worst ratio",w2);assert w2<5.31
