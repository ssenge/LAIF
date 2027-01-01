"""Uniform rooted bipartite maps with prescribed face degrees via labelled mobiles; dual distances; layer exploration on the real map."""
import random,sys,time
from collections import Counter,deque
def sample(d,rng):                       # d: {c: count}
    n=sum(c*k for c,k in d.items()); nb=sum(d.values()); V=n-nb+1
    bl=[c for c,k in d.items() for _ in range(k)]; word=bl+[0]*(V-1); rng.shuffle(word); word.append(0)
    lists=[];cur=[]                      # V lists of blacks; step sum(c-1)-1, total -1
    for x in word:
        if x: cur.append(x)
        else: lists.append(cur);cur=[]
    s=0;mn=0;at=0                        # cycle lemma (the last list ends with the forced 0; a uniform shift keeps the law uniform on trees)
    for i,l in enumerate(lists):
        s+=sum(l)-len(l)-1
        if s<mn: mn=s;at=i+1
    assert s==-1
    lists=lists[at:]+lists[:at]
    corner_v=[];lab=[0]*V;cnt=[0]
    # iterative DFS: stack of generators
    def bridge(c):
        pos=sorted(rng.sample(range(2*c-1),c-1)); pr=-1;o=[]
        for q in pos+[2*c-1]: o.append(q-pr-1-1);pr=q
        return o                         # c increments >=-1, sum 0
    def white(v,root):
        for c in lists[v]:
            corner_v.append(v); l=lab[v]; inc=bridge(c)
            for i in range(c-1):
                l+=inc[i]; cnt[0]+=1; u=cnt[0]; lab[u]=l; yield u
        if not root: corner_v.append(v)
    st=[white(0,True)]
    while st:
        u=next(st[-1],None)
        if u is None: st.pop()
        else: st.append(white(u,False))
    assert len(corner_v)==n and cnt[0]==V-1
    # successors
    m=min(lab); star=V; L=[lab[v] for v in corner_v]; succ=[-1]*n; last={}
    for i in range(2*n-1,-1,-1):
        k=i%n
        if i<n: succ[k]=last.get(L[k]-1,-1)
        last[L[k]]=k
    inc=[[] for _ in range(n)]; sl=[]
    for j in range(n):
        if succ[j]<0: sl.append(j)
        else: inc[succ[j]].append(j)
    rot=[0]*(2*n); vert=[0]*(2*n); order=[[] for _ in range(V+1)]
    for k in range(n):
        a=sorted(inc[k],key=lambda j:(k-j)%n)        # nearest predecessor first
        order[corner_v[k]]+= [2*j+1 for j in a]+[2*k]
    order[V]=[2*j+1 for j in reversed(sl)]
    for v,o in enumerate(order):
        for a,b in zip(o,o[1:]+o[:1]): rot[a]=b; vert[a]=v
    phi=[rot[h^1] for h in range(2*n)]
    face=[-1]*(2*n);F=[]
    for h in range(2*n):
        if face[h]<0:
            c=[]
            while face[h]<0: face[h]=len(F);c.append(h);h=phi[h]
            F.append(c)
    got=Counter(len(c) for c in F); assert got==Counter({2*c:k for c,k in d.items() if k}),"faces wrong"
    return n,V,vert,face,F,order,lab,m
def dual_bfs(face,F,s):
    D=[-1]*len(F);D[s]=0;q=deque([s])
    while q:
        f=q.popleft()
        for h in F[f]:
            g=face[h^1]
            if D[g]<0: D[g]=D[f]+1;q.append(g)
    return D
def primal_ok(n,V,vert,order,lab,m):
    D=[-1]*(V+1);D[V]=0;q=deque([V])
    while q:
        v=q.popleft()
        for h in order[v]:
            u=vert[h^1]
            if D[u]<0:D[u]=D[v]+1;q.append(u)
    return all(D[v]==lab[v]-m+1 for v in range(V))
def explore(n,vert,face,F,f0,v,rng):
    """peel towards v; returns H(v), sum A_t, label of each discovered face"""
    label={f0:0}; B=[(h,0) for h in F[f0]]; phase=0;H=0;A=0.;M=n
    removed=set()
    def comp(B):                          # does the disc with boundary B contain v, and its edge number
        seen=set();st=[h for h,_ in B];inb=set(st);ver=False;ed=set()
        while st:
            h=st.pop()
            if h in seen: continue
            seen.add(h);ed.add(h>>1);ver|=vert[h]==v
            if h^1 not in seen: st.append(h^1)
            if h not in inb: st+=F[face[h]]
        return ver,len(ed)
    while B:
        idx=[i for i,(h,l) in enumerate(B) if l==phase]
        H+=1
        while True:
            idx=[i for i,(h,l) in enumerate(B) if l==phase]
            if not idx: break
            i=rng.choice(idx); h,_=B[i]; P=len(B)//2
            B=B[i+1:]+B[:i]; pos=[k for k,(g,_) in enumerate(B) if g==h^1]
            if pos:
                a,b=B[:pos[0]],B[pos[0]+1:]
                ca=comp(a) if a else (False,0); cb=comp(b) if b else (False,0)
                assert ca[1]+cb[1]==M-1 and not(ca[0] and cb[0])
                if ca[0]: B,M=a,ca[1]
                elif cb[0]: B,M=b,cb[1]
                else: B,M=[],0
            else:
                f=face[h^1]; assert f not in label; label[f]=phase+1
                c=F[f];k=c.index(h^1); B=B+[(g,phase+1) for g in c[k+1:]+c[:k]]; M-=1
            assert len(B)%2==0
            A+=min(1,(1+abs(len(B)//2-P))/P)
        phase+=1; assert all(l==phase for _,l in B)
    return H,A,label
if __name__=="__main__":
    rng=random.Random(5)
    fam=[{2:40},{2:10,20:1},{6:6},{2:20,3:5,8:2},{3:3,25:1},{2:15,30:1},{1:10,2:15,5:3}]
    w=0;r=0;t0=time.time();cnt=0
    while time.time()-t0<40:
        d=fam[cnt%len(fam)]; n,V,vert,face,F,order,lab,m=sample(d,rng); assert primal_ok(n,V,vert,order,lab,m)
        f0=face[rng.randrange(2*n)]; D=dual_bfs(face,F,f0); best=0
        for v in rng.sample(range(V+1),4):
            H,A,la=explore(n,vert,face,F,f0,v,rng); assert H<=2*A+1e-9
            for h in order[v]:
                f=face[h]; assert D[f]<=la[f]<=H
            w=max(w,H/A); cnt+=1
        cnt+=1
    print("explorations",cnt,"all pass: faces, Euler, mobile labels=distances, (2), Lemma 1; max H/sumA = %.3f"%w)
