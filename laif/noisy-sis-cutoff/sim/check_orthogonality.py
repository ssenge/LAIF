import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[k]="1"
import numpy as np, itertools, math, random
from scipy.linalg import expm
rng=np.random.default_rng(1); random.seed(1)
def graph(n,E):
    N=[[] for _ in range(n)]
    for u,v in E: N[u].append(v); N[v].append(u)
    return N
def cyc(n): return graph(n,[(i,(i+1)%n) for i in range(n)])
GR={"C5":cyc(5),"C6":cyc(6),"K4":graph(4,list(itertools.combinations(range(4),2))),"star6":graph(6,[(0,i) for i in range(1,6)]),
"path6":graph(6,[(i,i+1) for i in range(5)]),"tri+tail":graph(5,[(0,1),(1,2),(0,2),(2,3),(3,4)]),"spider":graph(6,[(0,1),(0,2),(0,3),(1,4),(2,5)])}
PAR=[(1,1,.2),(.3,1,1),(.2,1,3),(1,.3,2),(.1,.5,.5),(.5,2,6)]
def gen(N,a,k,l):
    n=len(N);M=1<<n;L=np.zeros((M,M))
    for x in range(M):
        for v in range(n):
            r=k if x>>v&1 else a+l*sum(x>>w&1 for w in N[v])
            L[x,x^(1<<v)]+=r;L[x,x]-=r
    return L
def dual(N,a,k,l):   # killed dual on sets, killed at rate a|A|; state 0 = extinct
    n=len(N);M=1<<n;Q=np.zeros((M,M))
    for A in range(1,M):
        for v in range(n):
            if A>>v&1:
                Q[A,A^(1<<v)]+=k;Q[A,A]-=k+a
                for u in N[v]: Q[A,A|(1<<u)]+=l;Q[A,A]-=l
    return Q
def stat(L):
    M=len(L);B=np.vstack([L.T,np.ones(M)]);return np.linalg.lstsq(B,np.r_[np.zeros(M),1],rcond=None)[0]
def pairchain(N,a,k,l):  # (X^0, D) : 3-state per vertex, gives p_s(v)=P(D nonempty)
    n=len(N);M=3**n;pw=[3**i for i in range(n)];L=np.zeros((M,M))
    for s in range(M):
        d=[s//pw[i]%3 for i in range(n)]  # 0 healthy both,1 only in larger,2 both
        for v in range(n):
            n1=sum(d[w]==1 for w in N[v]);n2=sum(d[w]==2 for w in N[v])
            for t,r in ((0,k if d[v] else 0),(2,a+l*n2 if d[v]!=2 else 0),(1,l*n1 if d[v]==0 else 0)):
                if r: L[s,s+(t-d[v])*pw[v]]+=r;L[s,s]-=r
    return L,pw
def C3(a,k,l,D):
    c=min(a,k)/(1+a+k);return 12*(D*D+1)*math.exp(l*D)*(4/c**2+8*l*l*D*D/c)
bad=[];mx={"op/p*":0,"op/(C3p*)":0,"load":(0,),"win":0,"thm2":0,"thm3":0,"lem6":0,"avgload":0}
for g,N in GR.items():
  n=len(N);D=max(map(len,N))
  for a,k,l in PAR:
    L=gen(N,a,k,l);M=1<<n;Q=dual(N,a,k,l);mu=stat(L)
    bits=np.array([[A>>v&1 for v in range(n)] for A in range(M)],float)
    occ=np.linalg.solve(-Q[1:,1:],bits[1:])           # E int 1{v in A} ds
    J=a*sum(occ[(1<<w)-1] for w in range(n)); Jm=J.max()
    mx["avgload"]=max(mx["avgload"],J.mean()); mx["load"]=max(mx["load"],(Jm,g,a,k,l))
    if g in("C5","C6","K4") and Jm>1+1e-9: bad.append(("T",g))
    if l*D<a+k and Jm>a/(a+k-l*D)+1e-9: bad.append(("S",g))
    B=Jm/a
    # p_s by pair chain for n<=5, else the bound p<=col
    if n<=5: PL,pw=pairchain(N,a,k,l); zero=np.array([all(s//q%3!=1 for q in pw) for s in range(3**n)])
    def p(s):
        if n<=5: return max(1-sum(expm_row(PL,pw[v],s)[zero]) for v in range(n))
        E=expm(s*Q);return max(sum(E[1<<w]@bits[:,v] for w in range(n)) for v in range(n))
    def expm_row(Lm,i,s):
        from scipy.sparse.linalg import expm_multiply
        from scipy.sparse import csr_matrix
        e=np.zeros(len(Lm));e[i]=1;return expm_multiply(csr_matrix(Lm.T)*s,e)
    for s in (1,1.5,2.5,4):
        ps=p(s-1);P=expm(s*L)
        op=max(np.linalg.eigvalsh((lambda R:(R/P[x])@R.T)(np.array([P[x^(1<<v)]-P[x] for v in range(n)])))[-1] for x in range(M))
        mx["op/p*"]=max(mx["op/p*"],op/ps);mx["op/(C3p*)"]=max(mx["op/(C3p*)"],op/ps/C3(a,k,l,D))
        if n<=5 and s>=2: mx["lem6"]=max(mx["lem6"],ps/(B*math.exp(-(s-2)/B)))
    # window for every start, and Theorem 3 with the exact eta at small steps
    dt=.05;P=expm(dt*L);R=np.eye(M);T=[];tau=[]
    for i in range(4000):
        T.append(.5*abs(R-mu).sum(1));tau.append(.5*((R-mu)**2/(R+mu)).sum(1))
        if T[-1].max()<.02: break
        R=R@P
    T=np.array(T);tau=np.array(tau)
    if (T>np.minimum(1,n*np.exp(-a*dt*np.arange(len(T))))[:,None]+1e-9).any(): bad.append(("Thm1",g))
    if ((T**2>tau+1e-9)|(tau>T+1e-9)).any(): bad.append(("tau",g))
    e=.1;w=max((T[:,x]>e).sum()-(T[:,x]>1-e).sum() for x in range(M))*dt
    C2=C3(a,k,l,D)*max(k,a+l*D);ell=2+B*max(0,math.log(2*C2*B*B))
    mx["win"]=max(mx["win"],w/(ell*math.ceil(3*math.log(1/e)/math.log(2))))
    def ratio(nu,Pl):
        nn=nu@Pl;S=Pl/np.sqrt(nn);W=S.T@(nu[:,None]*S)-np.outer(np.sqrt(nn),np.sqrt(nn));return max(0,np.linalg.eigvalsh(W)[-1])
    for st in (.3,1):
        Pl=expm(st*L);Pu=expm(.7*L)
        for x in range(0,M,7):
            nu=Pu[x];eta=max(ratio(nu,Pl),ratio(mu,Pl));f=lambda q:.5*((q-mu)**2/(q+mu)).sum()
            t0,t1=f(nu),f(nu@Pl);mx["thm3"]=max(mx["thm3"],(t1/(1-t1))/(eta*t0/(1-t0)))
    Pl=expm(min(ell,10)*L);Pu=expm(.7*L);mx["thm2"]=max(mx["thm2"],max(ratio(Pu[x],Pl) for x in range(0,M,7)))
    # (ii) biases and generator identities of (i),(iii)
    for t in (.5,2):
        P=expm(t*L);c=a+k+l*D;v0=mu@bits
        if ((v0-P[0]@bits)<math.exp(-c*t)*a/c-1e-10).any() or ((P[-1]@bits-v0)<math.exp(-c*t)*k/c-1e-10).any(): bad.append(("ii",g))
    chi=np.array([[float(x&A==0) for A in range(M)] for x in range(M)]);cf=np.linalg.solve(chi,L@chi)
    sz=bits.sum(1)
    if (abs(cf).sum(0)>2*(a+k+l*D)*sz+1e-8).any(): bad.append(("chi",g))
    m=a/(a+k);phi=np.array([[np.prod([(x>>v&1)-m for v in range(n) if A>>v&1]) for A in range(M)] for x in range(M)])
    cf=np.linalg.solve(phi,L@phi)+np.diag((a+k)*sz)
    if (abs(cf).sum(0)>2.25*l*D*sz+1e-6).any(): bad.append(("phi",g))
    i,j=np.where(abs(cf)>1e-7)
    if ((sz[i]>sz[j]+1)|(sz[i]<sz[j]-2)).any(): bad.append(("phi size",g))
print("violations",bad);[print(q,v) for q,v in mx.items()]

# --- 4.3 directly: conditional law given GG_j, windows, carries, Bessel with m_v
def cond(N,a,k,l,col,opt,start,ev,win,n):
    M=1<<n;r=a+k;pv=np.zeros(M);pv[start]=1;idx=np.arange(M)
    def hit(pv,v,val):
        q=np.zeros(M);np.add.at(q,(idx|1<<v) if val else (idx&~(1<<v)),pv);return q
    for t,kind,d in ev:
        if kind=="arrow":
            u,v=d;q=np.zeros(M);np.add.at(q,np.where(idx>>u&1,idx|1<<v,idx),pv);pv=q
        elif kind=="mark":
            if not any(v==d[0] and s<t<e for s,e,vs in win for v in vs): pv=hit(pv,*d)
        else:
            L_,vs=d;e=math.exp(-r*L_)
            for v in vs: pv=e*pv+(1-e)*(a/r*hit(pv,v,1)+k/r*hit(pv,v,0))
    return pv
def bessel(N,a,k,l):
    n=len(N);ar=[];mk=[]
    for v in range(n):
        for u in N[v]: ar+=[(t,"arrow",(u,v)) for t in rng.random(rng.poisson(l))]
        for val,r in ((1,a),(0,k)): mk+=[(t,"mark",(v,val)) for t in rng.random(rng.poisson(r))]
    ar.sort();c1=min(a,k)/(1+a+k);w={};out=0;wrong=0
    for v in range(n):
        h=[x for x in ar if v in x[2]];t1=h[0][0] if h else 9;l1=min(t1,.5);A=(0,l1,(v,));mA=1/(c1*l1);w[v]=("A",A,mA)
        if t1<=.5:
            o=sum(h[0][2])-v;h2=[x[0] for x in ar if x[0]>t1 and (v in x[2] or o in x[2])];l2=min((h2[0] if h2 else 9)-t1,.5);mB=1/(c1*l2)**2
            if mB<mA or rng.random()<.7: w[v]=("B",(t1,t1+l2,(v,o)),mB)
    nB=0
    for base in range(3):
        for opt in "AB":
            cl=[v for v in range(base,n-(n%3),3) if w[v][0]==opt]
            if not cl: continue
            nB+=opt=="B" and len(cl)>1
            win=[w[v][1] for v in cl]
            ev=sorted(ar+mk+[(e,"end",(e-s,vs)) for s,e,vs in win],key=lambda z:(z[0],z[1]!="end"))
            x=int(rng.integers(1<<n));P=cond(N,a,k,l,base,opt,x,ev,win,n)
            Rw=np.array([(cond(N,a,k,l,base,opt,x^(1<<v),ev,win,n)-P)/math.sqrt(w[v][2]) for v in cl])
            sup=P>1e-300;assert abs(Rw[:,~sup]).max(initial=0)<1e-12
            out=max(out,np.linalg.eigvalsh((Rw[:,sup]/P[sup])@Rw[:,sup].T)[-1])
    return out,nB
b=[bessel(N,a,k,l) for N in (cyc(9),) for a,k,l in PAR[1:] for _ in range(60)]
print("4.3 Bessel norm max (bound 1)",max(x[0] for x in b),"multi-vertex B classes",sum(x[1] for x in b))

# --- (E1),(E2): drift with arbitrary outside infections; K0 region reached by parameter choice
def drift(kind,a,k,l,Dl,frac,d=9):
    a2=a*frac;a1=a-a2;be=k/(k+a1)
    if kind=="E1":
        lo=l*be/(l+a1);hi=1/(Dl-1)
        if lo>=hi: return None
        rh=(lo+hi)/2;K0=l/(rh*a2)
        if -K0*math.log(be)>600: return None  # float overflow, skipped
        Psi=(l/rh)*be**-K0/(l+a1-l*be/rh)
        def V(i,O): return rh**(d-i)*(1+Psi*be**sum(j<i for j in O))
    else:
        p1=k/(k+a1+l*(1-be));p2=be*p1;hi=min(1,(Dl-1)**-2)
        if p1>=hi: return None
        rh=(p1+hi)/2;K0=l/(rh*a2);b_=(d+1)//2
        if -K0*math.log(p2)>600: return None
        Psi=(1/rh)/(1-p1/rh)*p2**-K0
        def V(i,O):
            q=1;un=0
            for j in range(b_):
                if i<2*j: un+=1
                else: q*=(1,p1,p2)[(2*j in O)+(2*j+1 in O)]
            return rh**un*(1+Psi*q)
    worst=-9;big=0
    for i in range(d):
        for m in range(1<<(i+1)):
            O=frozenset(j for j in range(i+1) if m>>j&1);v=V(i,O)
            for mode in range(4):           # extra infections: none / all strong / random / random plus order violation
                x=-a*len(O)*v+k*sum(V(i,O-{j})-v for j in O)
                for j in range(i+1):
                    if j in O: continue
                    nb=sum(t in O for t in (j-1,j+1));ex=(0,20,10*random.random(),10*random.random())[mode]
                    dv=V(i,O|{j})-v
                    assert dv<=1e-12*v
                    x+=(l*nb+ex)*dv
                if i in O: x+=l*(V(i+1,O|{i+1})-v)
                if mode==3: x-=5*random.random()*v
                worst=max(worst,x/v)
            big+=len(O)>=K0
    return worst,K0,big
for kind in("E1","E2"):
    res=[]
    for a,k,l,Dl in [(1,1,.2,3),(4,1,1,3),(2,1,10,3),(3,1,.5,4),(6,1,3,5),(1,.1,20,3),(1,.1,5,4),(5,1,.3,3),(2,.5,.2,3),(3,.3,1,3)]:
        for fr in (.05,.3,.6):
            r=drift(kind,a,k,l,Dl,fr)
            if r: res.append(r)
    print(kind,"cases",len(res),"max drift/V",max(r[0] for r in res),"states with |O|>=K0",sum(r[2] for r in res),"min K0",min(r[1] for r in res))

# --- exact R(pi) (dual + last visited index) against the bound of (E1)/(E2)
def Rpi(N,a,k,l,path):
    n=len(N);d=len(path)-1;M=1<<n;Q=np.zeros((d*M,d*M));g=np.zeros(d*M);pos={v:i for i,v in enumerate(path)}
    for i in range(d):
        for A in range(M):
            s=i*M+A;Q[s,s]-=1e-300 if A else 1
            for v in range(n):
                if not A>>v&1: continue
                Q[s,i*M+(A^(1<<v))]+=k;Q[s,s]-=k+a
                for u in N[v]:
                    if A>>u&1: continue
                    Q[s,s]-=l
                    if pos.get(u,0)<=i or u not in pos: Q[s,i*M+(A|1<<u)]+=l
                    elif pos[u]==i+1 and v==path[i]:
                        if i+1==d: g[s]+=l
                        else: Q[s,(i+1)*M+(A|1<<u)]+=l
    return np.linalg.solve(-Q,g)[1<<path[0]]
K33=graph(6,[(i,j) for i in range(3) for j in range(3,6)]);prism=graph(6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)])
top={"E1":0,"E2":0};cnt=0
for N,ps in ((K33,[(0,3),(0,3,1),(0,3,1,4),(0,3,1,4,2),(0,3,1,4,2,5)]),(prism,[(0,1),(0,1,4),(0,1,4,5),(0,1,2,5,4,3)])):
    for a,k,l in [(1,1,.2),(4,1,1),(2,1,10),(1,.1,20),(3,.3,1),(.5,.1,8)]:
        for fr in (.1,.4,.7):
            for kind in top:
                a2=a*fr;a1=a-a2;be=k/(k+a1)
                if kind=="E1":
                    lo=l*be/(l+a1)
                    if lo>=.5: continue
                    rh=(lo+.5)/2;e=-l/(rh*a2)*math.log(be)
                    if e>600: continue
                    Psi=(l/rh)*math.exp(e)/(l+a1-l*be/rh);bd=lambda d:(1+Psi)*rh**d
                else:
                    p1=k/(k+a1+l*(1-be))
                    if p1>=.25: continue
                    rh=(p1+.25)/2;e=-l/(rh*a2)*math.log(be*p1)
                    if e>600: continue
                    Psi=(1/rh)/(1-p1/rh)*math.exp(e);bd=lambda d:(1+Psi)*rh**((d+1)//2-1)
                for p in ps: cnt+=1;top[kind]=max(top[kind],Rpi(N,a,k,l,p)/bd(len(p)-1))
print("R(pi)/bound, max",top,"cases",cnt)

# --- window on growing transitive graphs, every start of C_n up to rotation not used (all starts)
for a,k,l in [(.2,1,3),(1,1,.2),(.1,.5,.5)]:
    for n in (4,6,8,9):
        L=gen(cyc(n),a,k,l);mu=stat(L);M=1<<n;P=expm(.1*L);R=np.eye(M);a9=np.zeros(M);a1=np.zeros(M)
        while True:
            D=.5*abs(R-mu).sum(1);a9+=D>.9;a1+=D>.1
            if D.max()<=.1: break
            R=R@P
        print("C%d"%n,(a,k,l),"window .9->.1 max over starts %.1f, t_mix(.1) in [%.1f,%.1f]"%((a1-a9).max()*.1,a1.min()*.1,a1.max()*.1))
