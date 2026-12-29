# Small end-to-end run of the phase algorithm with volume IR (toy parameters, MPX clustering), hub graphs n<=9.
import random, sys
sys.argv=sys.argv[:1]+['1']
exec(open(__file__.replace('end_to_end.py','lemmas.py')).read().split('rng=random.Random')[0])
def mpx(adj,rho,rng):
    n=len(adj); sh=[rng.expovariate(rho/2) for _ in range(n)]; D=[dist_from(adj,u) for u in range(n)]
    return [min((u for u in range(n) if v in D[u]), key=lambda u:D[u][v]-sh[u]) for v in range(n)]
rng=random.Random(7); fails=runs=0; eps=0.15
for t in range(25):
    n=rng.randint(6,9); adj=rnd_graph(n,rng,rng.randint(1,2))
    if adj is None: continue
    l=[rng.randint(0,1) for _ in range(n)]; P=6; dl=eps/(4*P); R=eps/4; D1=3
    for ph in range(P):
        cl=mpx(adj,0.6,rng)
        for c in set(cl):
            C={v for v in range(n) if cl[v]==c}
            while True:
                found=None
                for S in subsets(sorted(C)):
                    if any(w not in C for a in S for w in adj[a]): continue
                    if max(dist_from(adj,a).get(b,99) for a in S for b in S)>D1: continue
                    if IR(adj,l,S)>=R and minimal(adj,l,S): found=S;break
                if not found: break
                l=best(adj,l,found)[1]
        R+=3*dl
    bad=[v for v in range(n) if sum(l[w]!=l[v] for w in adj[v]) < (0.5-eps)*len(adj[v])]
    runs+=1; fails+=bool(bad)
print("runs",runs,"unbalanced outputs",fails)
