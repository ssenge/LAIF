"""Separately written check from the definition. Floating point: search for a counterexample on graphs (n = 3,...,7) and hypergraphs (n = 4, 5).
Exact fractions: inequalities (N) and (E) of PROOF.md on random f, and the matrix of Section 6. Needs numpy."""
import itertools as I, random, numpy as np, time
from fractions import Fraction as F
from collections import Counter
random.seed(5); rng=np.random.default_rng(5)
def ms(S,k): return list(I.combinations_with_replacement(S,k))
def NB(n,k,B):                      # redistribution uniform over multisets of the B-particles
    st=ms(range(n),k); ix={s:i for i,s in enumerate(st)}; M=np.zeros((len(st),)*2)
    for s in st:
        out=[x for x in s if x not in B]; T=ms(B,k-len(out))
        for t in T: M[ix[s],ix[tuple(sorted(out+list(t)))]]+=1/len(T)
    return M
def down(n,k):
    st=ms(range(n),k); ix={s:i for i,s in enumerate(st)}; R=[]
    for xi in ms(range(n),k-1):
        r=[0]*len(st)
        for x in range(n): r[ix[tuple(sorted(xi+(x,)))]]+=xi.count(x)+1
        R.append(r)
    return R
def basis(n,k):
    A=np.array(down(n,k),float); u,s,vt=np.linalg.svd(A); r=(s>1e-9).sum(); return vt[r:].T
C={}
def ops(n,blocks):
    if (n,len(blocks)) not in C:
        o=[]
        for k in (1,3):
            K=basis(n,k); P=[]
            for B in blocks:
                N=NB(n,k,B); assert abs(N-N.T).max()<1e-12 and abs(N@N-N).max()<1e-12
                assert abs(N@K-K@(K.T@N@K)).max()<1e-9
                P.append(np.eye(K.shape[1])-K.T@N@K)
            o.append(np.array(P))
        C[n,len(blocks)]=o
    return C[n,len(blocks)]
def om(n,bl,w): return [np.linalg.eigvalsh(np.tensordot(w,o,1))[0] for o in ops(n,bl)]
t0=time.time()
for n in range(3,8):
    E=list(I.combinations(range(n),2)); best=(9,);cnt=0
    def tst(w,name):
        global best,cnt
        a,b=om(n,E,np.array(w,float)); cnt+=1
        assert b>=a-1e-10*max(w),(n,name,w,a,b)
        if a>1e-7*max(w) and b/a<best[0]: best=(b/a,name,list(np.round(w,4)))
        return b/a if a>1e-7*max(w) else 9
    named={'star':[float(e[0]==0) for e in E],'path':[float(e[1]==e[0]+1) for e in E],'complete':[1.]*len(E),
     'cycle':[float(e[1]==e[0]+1 or e==(0,n-1)) for e in E],'barbell':[1. if (e[0]<n//2)==(e[1]<n//2) else 1e-4 for e in E],
     'K-minus-edge':[float(e!=(0,1)) for e in E],'pendant':[1. if e[0]>0 else float(e[1]==1) for e in E]}
    print(n,{a:round(tst(w,a),5) for a,w in named.items()})
    for _ in range(60 if n==7 else 200):
        tst(np.exp(rng.normal(0,rng.choice([.5,2,5]),len(E)))*(rng.random(len(E))<rng.choice([.4,.7,1])) + (1e-300),'rand')
    w=np.array(best[2]); cur=best[0]                       # hill-climb on ratio
    for i in range(60 if n==7 else 300):
        v=w*np.exp(rng.normal(0,.4,len(E)))+(rng.random(len(E))<.05)*.1; r=tst(v,'climb')
        if r<cur: cur,w=r,v
    print('  min ratio',best,'tests',cnt,'t',round(time.time()-t0,1),flush=True)
# exact N and E
def kern(n):
    R=[[F(v) for v in r] for r in down(n,3)]; piv=[]; r=0; N=len(R[0])
    for c in range(N):
        p=next((i for i in range(r,len(R)) if R[i][c]),None)
        if p is None: continue
        R[r],R[p]=R[p],R[r]; d=R[r][c]; R[r]=[v/d for v in R[r]]
        for i in range(len(R)):
            if i!=r and R[i][c]: q=R[i][c]; R[i]=[a-q*b if b else a for a,b in zip(R[i],R[r])]
        piv.append(c); r+=1
    return R[:r],piv,N
def var(g): return sum(v*v for v in g)-F(sum(g))**2/len(g)
for n in (4,5,6,8):
    R,piv,N=kern(n); st=ms(range(n),3); m=n-2; mn=[9,9]
    for tr in range(25):
        x=[F(0)]*N; sp=random.choice([.1,.5,1])
        for c in range(N):
            if c not in piv and random.random()<sp: x[c]=F(random.randint(-9,9))
        for r,p in zip(R,piv): x[p]=-sum(a*b for a,b in zip(r,x) if a and b)
        d=dict(zip(st,x)); f=lambda *t:d[tuple(sorted(t))]
        for r in down(n,3): assert sum(a*b for a,b in zip(r,x))==0
        V=range(n); T=[(F(5,9),[f(a,y,z) for a in V]) for y,z in I.combinations(V,2)]
        for y in V:
            T.append((F(1,36),[sum(f(a,y,z) for z in V if z!=y)-3*f(a,y,y) for a in V]))
            T.append((F(1,4*m),[sum(f(a,y,z) for z in V) for a in V]))
        T.append((F(1,9*m),[f(a,a,a) for a in V]))
        nn=sum(v*v for v in x)
        if nn==0: continue
        l=sum(c*var(g) for c,g in T); assert l>=nn; mn[0]=min(mn[0],float(l/nn))
        for a,b in I.combinations(V,2):
            cl={}
            for s in st: cl.setdefault(tuple(q for q in s if q not in(a,b)),[]).append(d[s])
            rt=sum(var(g) for g in cl.values()); lf=sum(c*(g[a]-g[b])**2/2 for c,g in T); assert lf<=rt
            if rt: mn[1]=min(mn[1],float(1-lf/rt))
    print('exact N,E ok n',n,'min N ratio, min E slack',mn,round(time.time()-t0,1),flush=True)
# table C, exact by exact kernel basis
n=4;R,piv,N=kern(4);st=ms(range(4),3);K=[]
for c in range(N):
    if c in piv: continue
    x=[F(0)]*N;x[c]=F(1)
    for r,p in zip(R,piv): x[p]=-r[c]
    K.append(x)
pr=ms(range(4),2)
def cc(p,q):
    a,b=p[0]==p[1],q[0]==q[1]
    if a and b: return F(1025,363) if p==q else F(-70,121)
    if a!=b: return F(1403,1452) if set(p)&set(q) else F(-1295,1452)
    return [F(-1),F(0),F(159,121)][len(set(p)&set(q))]
def Tm(x,p):
    d=dict(zip(st,x)); g=[d[tuple(sorted((a,)+p))] for a in range(4)]; s=sum(g)/4; return [v-s for v in g]
G=[[Tm(x,p) for p in pr] for x in K]
ok=all(sum(cc(p,q)*sum(u*v for u,v in zip(G[i][a],G[j][b])) for a,p in enumerate(pr) for b,q in enumerate(pr))==sum(u*v for u,v in zip(K[i],K[j])) for i in range(len(K)) for j in range(len(K)))
print('C isometry exact',ok,'dim H3',len(K),'eig C',np.round(np.linalg.eigvalsh([[float(cc(p,q)) for q in pr] for p in pr]),6))
def ldl(M):
    M=[r[:] for r in M]
    for i in range(len(M)):
        if M[i][i]<0 or (M[i][i]==0 and any(M[i][i:])): return False
        if M[i][i]:
            for j in range(i+1,len(M)):
                c=M[j][i]/M[i][i]; M[j]=[a-c*b for a,b in zip(M[j],M[i])]
    return True
print('C psd exact',ldl([[cc(p,q) for q in pr] for p in pr]))
# hypergraphs n=4, 5
for n in (4,5):
    H=[b for r in range(2,n+1) for b in I.combinations(range(n),r)]; b=9
    for _ in range(400):
        w=np.exp(rng.normal(0,3,len(H)))*(rng.random(len(H))<rng.choice([.3,.6,1]))
        a,c=om(n,H,w)
        if a>1e-7*max(w.max(),1e-9): b=min(b,c/a)
    print('hyper',n,'min ratio',b,round(time.time()-t0,1))
