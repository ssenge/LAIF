"""Brute-force check of the support lemma (Lemma 2.2) on random trees with two groups of ports."""
import itertools, random
random.seed(5)
# (a) Support lemma: in a tree K, pins on port sets of distinct groups pairwise >= 4 apart; each group's pin
#     individually feasible  =>  jointly feasible.  Pins: 'in' (1,0), 'outext' (0,1), 'outint' (0,0).
def rand_tree(n): return [(i,random.randrange(i)) for i in range(1,n)]
def dist_all(n,adj):
    D=[[99]*n for _ in range(n)]
    for s in range(n):
        D[s][s]=0; fr=[s]
        while fr:
            nf=[]
            for x in fr:
                for y in adj[x]:
                    if D[s][y]==99: D[s][y]=D[s][x]+1; nf.append(y)
            fr=nf
    return D
def feasible(n,adj,pins):
    for s in itertools.product((0,1),repeat=n):
        ok=True
        for v in range(n):
            if s[v] and any(s[u] for u in adj[v]): ok=False;break
            p=pins.get(v)
            if p=='in' and not s[v]: ok=False;break
            if p in('outext','outint') and s[v]: ok=False;break
            if p=='outext': continue
            if not s[v] and not any(s[u] for u in adj[v]): ok=False;break
        if ok: return True
    return False
tested=0
while tested<300:
    n=random.randint(8,13); E=rand_tree(n); adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    D=dist_all(n,adj)
    # two groups of ports: group 1 near vertex a, group 2 near vertex b, ports of different groups >=4 apart
    a,b=random.sample(range(n),2)
    g1=[v for v in range(n) if D[a][v]<=1 and random.random()<.7]; g2=[v for v in range(n) if D[b][v]<=1 and random.random()<.7]
    if not g1 or not g2 or min(D[x][y] for x in g1 for y in g2)<4: continue
    opts=('in','outext','outint')
    for _ in range(5):
        p1={v:random.choice(opts) for v in g1}; p2={v:random.choice(opts) for v in g2}
        if feasible(n,adj,p1) and feasible(n,adj,p2):
            assert feasible(n,adj,{**p1,**p2}), (E,p1,p2)
            tested+=1
print('support lemma: %d feasible pairs, all jointly feasible'%tested)
