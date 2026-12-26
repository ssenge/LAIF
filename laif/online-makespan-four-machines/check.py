# independent exact checker: plays every algorithm choice against the tree. Node = (next job, offline schedule incl. it, map load-of-chosen-machine -> child)
import json,sys,random
from fractions import Fraction as F
def dup(p):
    d=dict(p); assert len(d)==len(p),"dup keys"; return d
D=json.load(open(sys.argv[1]),object_pairs_hook=dup); N=D['nodes']; C=F(730721651,421779125); MODE=sys.argv[2]; dups={}
seen={}; visits=0; wins=[]; bad=[]; lens=set(); nodeseen={}; stopdepth={}; distinctjobs=set(); unusedkeys=0
sys.setrecursionlimit(10000)
def optub(jobs,a):
    assert len(a)==len(jobs),("len",len(a),len(jobs)); assert all(type(x) is int and 0<=x<4 for x in a)
    m=[0]*4
    for p,x in zip(jobs,a): m[x]+=p
    return max(m)
def play(i,loads,jobs):
    """value forced by adversary = min over choices of max(ratio now, continuation)"""
    global visits,unusedkeys
    k=(i,loads,jobs)
    if k in seen: return seen[k]
    visits+=1; n=N[i]; p=n['job']; assert type(p) is int and p>0; distinctjobs.add(p)
    nodeseen.setdefault(i,set()).add((loads,jobs))
    js=jobs+(p,); o=optub(js,n['opt']); assert o>=max(p,-(-sum(js)//4))
    nx={}
    for a,b in n['next']:
        assert type(a) is int; nx.setdefault(a,[]).append(b)
    for a in nx:
        if len(nx[a])>1: dups[(i,a)]=nx[a]
    unusedkeys+=len(set(nx)-set(loads))
    val=None
    for l in sorted(set(loads)):
        L=list(loads); L.remove(l); L.append(l+p); L=tuple(sorted(L)); r=F(max(L),o)
        if l in nx: v=max(r,{'first':lambda q:play(q[0],L,js),'last':lambda q:play(q[-1],L,js),'worst':lambda q:min([play(z,L,js) for z in q])}[MODE](nx[l]))
        else:
            v=r; wins.append((r,i,l,len(js))); stopdepth[len(js)]=stopdepth.get(len(js),0)+1
            if r<C: bad.append((i,l,float(r)))
        val=v if val is None else min(val,v)
    if not nx: lens.add(len(js))
    seen[k]=val; return val
v=play(D['root'],(0,0,0,0),())
print("game value",v,float(v),"== claim",v==C,"> old",v>F(14350,8283),float(v-F(14350,8283)))
w=min(wins); print("min stop ratio",w[0]==v,[x[1:] for x in wins if x[0]==w[0]][:5],"stops",len(wins),"bad",len(bad))
print("visited",visits,"nodes reached",len(nodeseen),"of",len(N),"multi-state nodes",sum(len(s)>1 for s in nodeseen.values()),"path lengths",lens,"unused keys",unusedkeys)
print('duplicate keys',len(dups),list(dups.items())[:3])
print("distinct (loads) states",len({l for s in nodeseen.values() for l,_ in s}),"distinct job sizes",len(distinctjobs),"stops by depth",sorted(stopdepth.items()))
# labelled machines, no symmetry reduction: random algorithms, incl. ones avoiding immediate loss
random.seed(1); mn=None
for t in range(100000):
    M=[0]*4; js=[]; i=D['root']; best=F(0)
    greedy=random.random()<.9
    while True:
        n=N[i]; p=n['job']; js.append(p); nx={}
        for a,b in n['next']:
            if MODE=='last' or a not in nx: nx[a]=b
        if MODE=='worst': nx={a:random.choice([b for z,b in n['next'] if z==a]) for a in nx}
        c=[q for q in range(4) if M[q] in nx] if greedy else []
        q=random.choice(c or range(4)); l=M[q]; M[q]+=p
        best=max(best,F(max(M),optub(js,n['opt'])))
        if l not in nx: break
        i=nx[l]
    assert best>=C; mn=best if mn is None else min(mn,best)
print("labelled random play min",mn,float(mn))
