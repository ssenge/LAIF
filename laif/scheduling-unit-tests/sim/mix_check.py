# (1) constants of Theorem 3 (C), (2) RATE evaluated exactly on groups of equal jobs at very large n, (3) part (ii) for INC
import numpy as np, math
R=(27+6*math.sqrt(3))/23; rho=(1+math.sqrt(3+2*math.sqrt(5)))/2; phi=(1+math.sqrt(5))/2; w=rho-1; rng=np.random.default_rng(7)
tau=lambda n:(math.log(n)/n)**.25
def params(n):
    t=tau(n); e=19*t; d=e/6; k=math.ceil(17*math.log(n)/d**2); kap=1+math.ceil((8-R)/e); return t,e,d,k,kap
def first(b,lo=2.0,hi=1e30):
    for _ in range(300):
        m=math.sqrt(lo*hi)
        if R+50*tau(m)<=b: hi=m
        else: lo=m
    return hi
print('tau max for n>=2: MIX never uses RATE below n=%.3e; below 1.7453 from %.3e; below 1.65 from %.3e'%(first(rho,3),first(1.7453,3),first(1.65,3)))
assert all(R+50*tau(n)>rho for n in range(2,100000))
worst=0
for x in np.linspace(math.log(first(rho,3)*1.0001),math.log(1e200),40000):
    n=math.exp(x); t,e,d,k,kap=params(n); L=5.3*d+e+40*math.exp(-k*d*d/17)+20*kap*k/n; worst=max(worst,L/t); assert d<1/16 and L<=50*t
print('max L/tau over n up to 1e200: %.3f (claimed 48.6)'%worst)
def dmat(key,st,u,p,tie): # cost of the first completion for all group pairs; tie=1: row job wins ties
    key=np.where(st==2,p,key); G=len(u); a=np.arange(G)[:,None]; b=np.arange(G)[None,:]
    K1,K2=key[a],key[b]; t=(st==2)[a]*1.0+(st==2)[b]*1.0; w1=(st==2)[a]|np.zeros((G,G),bool); w2=(st==2)[b]|np.zeros((G,G),bool)
    K1=K1+np.zeros((G,G)); K2=K2+np.zeros((G,G)); done=np.zeros((G,G),bool); res=np.zeros((G,G)); S1,S2,U1,U2,P1,P2=[np.broadcast_to(z,(G,G)) for z in (st[a],st[b],u[a],u[b],p[a],p[b])]
    for _ in range(4):
        r=np.where(K1==K2,tie==1,K1<K2); wt=np.where(r,w1,w2); s=np.where(r,S1,S2); uu=np.where(r,U1,U2); pp=np.where(r,P1,P2); kk=np.where(r,K1,K2)
        fin=np.where(wt,pp,np.where(s==0,uu,np.where(pp<=kk,1+pp,np.inf))); new=~done&np.isfinite(fin); res[new]=(t+np.where(np.isfinite(fin),fin,0))[new]; done|=new
        mv=~done; t=np.where(mv,t+1,t); w1=np.where(mv&r,True,w1); w2=np.where(mv&~r,True,w2); K1=np.where(mv&r,P1,K1); K2=np.where(mv&~r,P2,K2)
    assert done.all(); return res
z0=(3+math.sqrt(3))/2
def run(n,inst):
    t,e,d,k,kap=params(n); C=kap-1; cl=[]
    for c in range(C):
        l=R+c*e; hi=min(l+e,8)-1e-12
        if inst==0 and not l<=z0<hi: continue
        if inst==1: atoms=[(l,0.,1/l),(hi,hi,1-1/l)]
        elif inst==0: atoms=[(z0,0.,1/z0),(z0,z0,1-1/z0)]
        elif inst==2: q=min(1,max(0,1/l*(1+rng.normal()*.02))); atoms=[(hi,0.,q),(l,l,1-q)]
        elif inst==3: q=rng.dirichlet([1,1,1]); pp=rng.random()*l; atoms=[(l,0.,q[0]),(hi,pp,q[1]),(hi,hi,q[2])]
        else:
            if l>2.6: continue
            atoms=[(l,0.,1/l*(1-d)),(hi,hi,1-1/l*(1-d))]
        cl.append((l,0,atoms,1.0))
    if inst in(3,4): cl.append((8.,1,[(9.,0.,.42),(40.,30.,.3),(12.,12.,.28)],len(cl)*.7))
    W=sum(c[3] for c in cl); key=[];st=[];u=[];p=[];cnt=[]
    for l,big,atoms,wt in cl:
        nc=n*wt/W; q=np.array([a[2] for a in atoms]); kk=min(k,nc); x=rng.multinomial(int(kk),q/q.sum())/int(kk) # sampling with replacement: k/n_c is tiny
        ps=sorted((a[1],y) for a,y in zip(atoms,x)); h=lambda z:sum(y*max(0,z-pv) for pv,y in ps)
        if h(l)>1:
            Q=0;M=0;al=None
            for i,(pv,y) in enumerate(ps):
                Q+=y;M+=y*pv; nx=ps[i+1][0] if i+1<len(ps) else 1e9
                if Q>0 and pv<=(1+M)/Q<=nx: al=(1+M)/Q;break
            s=1
        else: al=l;s=1 if big else 0
        for a,f,y in zip(atoms,q/q.sum(),x):
            for smp in(0,1):
                m=kk*y if smp else max(0,nc*f-kk*y)
                if m>0: key.append(al);st.append(2 if smp else s);u.append(a[0]);p.append(a[1]);cnt.append(m)
    key,st,u,p,cnt=map(np.array,(key,st,u,p,cnt)); m=np.minimum(1+p,u)
    dm=(dmat(key,st,u,p,1)+dmat(key,st,u,p,0))/2; assert np.allclose(dm,dm.T)
    A=cnt@dm@cnt/2; O=cnt@np.minimum(m[:,None],m[None,:])@cnt/2  # terms of order n are below 1e-9 of the total
    return A/O,R+50*t,cnt[st==2].sum()/n,len(cl)
for n in (4.6e10,1e12,1e14,1e16):
    for inst in (range(5) if n<2e12 else (0,4) if n<2e14 else (0,)):  # many classes only up to 1e12 (time)
        r=[run(n,inst) for _ in range(3 if inst in (1,2,3) else 20 if inst==0 else 6)]; assert max(x[0] for x in r)<=r[0][1]
        print('n=%.1e inst=%d classes=%d |S|/n=%.4f mean=%.6f max=%.6f  bound=%.4f  (mean-R)/tau=%.3f'%(n,inst,r[0][3],r[0][2],np.mean([x[0] for x in r]),max(x[0] for x in r),r[0][1],(np.mean([x[0] for x in r])-R)/tau(n)))
def inc(U,P):
    J=sorted(zip(U,rng.random(len(U)),P)); t=A=0;D=[];L=0; sm=[j for j in J if j[0]<rho]; rest=J[len(sm):]; n=len(rest)
    for x in sm: t+=x[0];A+=t
    for uu,_,pp in rest:
        t+=1
        if pp<=w: t+=pp;A+=t
        else:
            L+=1
            if L<=(1-uu/phi**2)*n+.5: t+=pp;A+=t
            else: D.append(pp)
    for pp in sorted(D): t+=pp;A+=t
    return A
wc=-1e9
for _ in range(30000):
    n=int(rng.integers(1,16)); U=rng.choice([rho-1e-9,rho,2.,R,phi**2*(1-.5/n),1.,5.,1000.],n)*rng.choice([1,1,rng.random()+.5],n); P=np.where(rng.random(n)<.35,0,np.where(rng.random(n)<.6,U,rng.random(n)*U)); m=np.sort(np.minimum(1+P,U)); O=float(np.cumsum(m).sum()); nn=int((U>=R).sum()); A=inc(U,P); wc=max(wc,(A-R*O)/max(nn,1)**2 if nn else A-R*O-1e-9); assert A<=R*O+2*nn*nn+1e-7 and A<=rho*O+1e-7
print('INC: max (ALG - R OPT)/n^2 = %.4f (allowed 2)'%wc)
