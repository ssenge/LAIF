"""One cluster of the listing algorithm, on random and planted hypergraphs of rank 3 and 4:
* every triangle or simplex with at least two members is listed by a vertex that holds all its hyperedges;
* the load bounds of the cases with huge vertices, heavy pairs and heavy sets;
* the port inequality in the proof of Lemma 1;
* the owner rule: the members own at least t^k tuples, and a member u at most 5 delta(u) t^k / V.
Every case has to occur. Runs in a few seconds, standard library only."""
import random, itertools, math, sys
from collections import defaultdict, Counter

def check_triangles(n, copies, members, rng):
    """copies: list of (a,b,eid), a<b. Listing of multigraph triangles with >=2 members."""
    F=[c for c in copies if c[0] in members or c[1] in members]
    deg=Counter(); 
    for a,b,_ in copies: deg[a]+=1; deg[b]+=1
    w=Counter(); D=Counter(); at=defaultdict(list); pc=defaultdict(list)
    for c in F:
        a,b,_=c; w[a]+=1; w[b]+=1; D[a,b]+=1; at[a].append(c); at[b].append(c); pc[a,b].append(c)
    nC=len({m for m in members if deg[m]}); V=sum(deg[m] for m in members)
    if not nC: return 0
    t=math.ceil((4*nC)**(1/3)); L=V/t**2
    for m in members: assert w[m]==deg[m]
    huge={y for y in w if w[y]>V/t}; assert len(huge)<=2*t
    heavy={p for p in D if D[p]>L and not set(p)&huge}
    recv=Counter(); send=Counter()
    for a,b in heavy:
        m=[x for x in (a,b) if x in members]; assert m
        h=min(m); o=a+b-h; recv[h]+=w[o]
        for c in at[o]:                       # holder of each copy at o is a member end
            holder = o if o in members else (c[0]+c[1]-o)
            assert holder in members; send[holder]+=1
    for x in recv: assert recv[x]<=t*deg[x], "recv"
    for x in send: assert send[x]<=t*deg[x], "send"
    for y in huge: assert len(F)<=V<=t*w[y]
    chi=[{v:rng.randrange(t) for v in range(n)} for _ in range(3)]
    box=defaultdict(set); load=Counter()
    for c in F:
        a,b,_=c
        if (a,b) in heavy or a in huge or b in huge: continue
        for i,j in ((0,1),(0,2),(1,2)):
            k=3-i-j
            for z in range(t):
                key=[0,0,0]; key[i]=chi[i][a]; key[j]=chi[j][b]; key[k]=z
                box[tuple(key)].add(c); load[tuple(key)]+=1
    listed=0
    for x,y,z in itertools.combinations(sorted(w),3):
        if len({x,y,z}&members)<2: continue
        P=[pc.get((x,y),[]),pc.get((x,z),[]),pc.get((y,z),[])]
        for T in itertools.product(*P):
            if len({c[2] for c in T})<3: continue
            h=sorted({x,y,z}&huge)
            hp=[p for p in ((x,y),(x,z),(y,z)) if p in heavy]
            if h:   know=set(at[h[0]])|set(F)
            elif hp:
                a,b=hp[0]; a_=min(v for v in (a,b) if v in members); know=set(at[a_])|set(at[a+b-a_])
            else:   know=box[chi[0][x],chi[1][y],chi[2][z]]
            assert set(T)<=know; listed+=1; HIT['t',0 if h else 1 if hp else 2]+=1
    return max(load.values(),default=0)/max(L,1)

def check_simplex(n, r, edges, members, rng):
    F=[e for e in edges if set(e)&members]
    hdeg=Counter(v for e in edges for v in e)
    cod=Counter(); link=defaultdict(set); star=defaultdict(set)
    for e in edges:
        for v in e: star[v].add(e)
    for e in F:
        for j in range(r+1):
            for S in itertools.combinations(e,j): cod[S]+=1; link[S].add(e)
    nC=len({m for m in members if hdeg[m]}); V=sum((r-1)*hdeg[m] for m in members)
    if not nC: return 0
    t=math.ceil((4*nC)**(1/(r+1)))
    heavy=lambda S: len(S)<=r-1 and len(S)>=1 and cod[S]>V/t**len(S)
    mins=[S for S in cod if heavy(S) and all(not heavy(R) for j in range(1,len(S)) for R in itertools.combinations(S,j))]
    recv=Counter(); ndest=Counter()
    for S in mins:
        a=S[0]; R=S[1:]; assert cod[R]<=V/t**len(R)
        recv[a]+=cod[R]
        for e in link[R]: ndest[e]+=1
    for a in recv: assert recv[a] <= r*2**r*t*cod[(a,)], "recv"
    for e in ndest: assert ndest[e] <= r*2**r*t, "dest"
    E=set(edges); chi=[{v:rng.randrange(t) for v in range(n)} for _ in range(r+1)]
    mset=set(mins); box=defaultdict(set); load=Counter()
    for e in F:
        if any(heavy(S) for j in range(1,r) for S in itertools.combinations(e,j)): continue
        for I in itertools.combinations(range(r+1),r):
            k=(set(range(r+1))-set(I)).pop()
            for z in range(t):
                key=[z]*(r+1)
                for i,v in zip(I,e): key[i]=chi[i][v]
                box[tuple(key)].add(e); load[tuple(key)]+=1
    verts=sorted({v for e in E for v in e})
    for s in itertools.combinations(verts,r+1):
        fac=list(itertools.combinations(s,r))
        if len(set(s)&members)<2 or not all(f in E for f in fac): continue
        assert set(fac)<=set(F)
        h=sorted((len(S),S) for j in range(1,r) for S in itertools.combinations(s,j) if S in mset)
        if h:
            S=h[0][1]; know=star[S[0]]|link[S[1:]]
        else: know=box[tuple(chi[i][v] for i,v in enumerate(s))]
        assert set(fac)<=know; HIT['s',len(h[0][1]) if h else 0]+=1
    return max(load.values(),default=0)/max(V/t**r,1)

def gadget(rng):
    # split of an expander gadget: between-part edges >= (c0/2)(d - largest part)
    d=rng.randrange(2,11)
    E={(i,(i+1)%d) for i in range(d)} | {(i,(i+d//2)%d) for i in range(d)}
    E={tuple(sorted(e)) for e in E if e[0]!=e[1]}
    c0=min(sum((a in S)!=(b in S) for a,b in E)/min(k,d-k)
           for k in range(1,d) for S in map(set,itertools.combinations(range(d),k)))
    lab=[rng.randrange(rng.randrange(1,5)) for _ in range(d)]
    assert sum(lab[a]!=lab[b] for a,b in E) >= c0/2*(d-max(Counter(lab).values()))-1e-9


def owners(delta, k):
    n=len(delta); V=sum(delta); t=math.ceil((4*n)**(1/k)); q=[]
    for d in delta:
        h=d.bit_length()-1
        q.append(-(-2**(h+2)*t**k//V) if 2**h*4*n>=V else 0)
        assert q[-1]<=5*d*t**k/V
    assert sum(q)>=t**k

HIT=Counter()

def random_instances(rng, count):
    for it in range(count):
        n=rng.randrange(6,20); r=rng.choice([3,4])
        W=[rng.paretovariate(rng.choice([0.6,1.2,5])) for _ in range(n)]
        hub=rng.sample(range(n),rng.choice([0,1,2]))
        E=set()
        for _ in range(rng.randrange(10,140)):
            e=set(hub if rng.random()<0.6 else [])
            while len(e)<r: e.add(rng.choices(range(n),W)[0])
            if len(e)==r: E.add(tuple(sorted(e)))
        E=sorted(E)
        mem=set(rng.sample(range(n),rng.randrange(2,n)))
        if rng.random()<0.3: mem-=set(hub)
        cop=[(a,b,i) for i,e in enumerate(E) for a,b in itertools.combinations(e,2)]
        check_triangles(n,cop,mem,rng)
        check_simplex(n,r,E,mem,rng)

def planted_instances(rng, count):
    for it in range(count):
        n=36; r=3
        core=list(range(7))
        E={e for e in itertools.combinations(core,3) if rng.random()<0.9}
        for p in range(rng.choice([1,4,7])):          # pairs inside the core with many extra hyperedges
            a,b=rng.sample(core,2)
            for z in rng.sample(range(7,n),rng.choice([6,14])): E.add(tuple(sorted((a,b,z))))
        hub=rng.randrange(7)
        for _ in range(rng.choice([0,60,150])):       # heavy vertex
            E.add(tuple(sorted([hub]+rng.sample(range(7,n),2))))
        for _ in range(rng.choice([30,200,500])): E.add(tuple(sorted(rng.sample(range(n),3))))
        E=sorted(E)
        mem=set(rng.sample(range(n),rng.choice([20,30,36])))
        if rng.random()<0.5: mem-={hub}
        cop=[(a,b,i) for i,e in enumerate(E) for a,b in itertools.combinations(e,2)]
        check_triangles(n,cop,mem,rng); check_simplex(n,r,E,mem,rng)

def star_instances(rng, count):
    for _ in range(count):       # simplices, r = 3, with a very heavy vertex 0 and a heavy pair {1, 2}
        n=30
        E=set(itertools.combinations(range(6),3))
        E|={tuple(sorted([0]+rng.sample(range(1,n),2))) for _ in range(250)}
        E|={(1,2,z) for z in range(6,n)}
        E|={tuple(sorted(rng.sample(range(1,n),3))) for _ in range(20)}
        mem=set(rng.sample(range(n),rng.choice([8,20,30])))
        if rng.random()<0.5: mem=set(rng.sample(range(1,6),2)+rng.sample(range(6,n),6))   # 0 is no member
        check_simplex(n,3,sorted(E),mem,rng)

if __name__=="__main__":
    rng=random.Random(1)
    for it in range(400): gadget(rng)
    owners([2047]*1000+[131071]*17,3)
    for it in range(3000):
        a=rng.choice([0.3,0.6,1.2,5])
        owners([1+min(int(rng.paretovariate(a)),10**7) for _ in range(rng.randrange(1,300))],rng.choice([3,4,5]))
    random_instances(rng,150); planted_instances(rng,8); star_instances(rng,60)
    for c in [("t",0),("t",1),("t",2),("s",0),("s",1),("s",2)]: assert HIT[c]>0, c
    print("ok", sorted(HIT.items()))
