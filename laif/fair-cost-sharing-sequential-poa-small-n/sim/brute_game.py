"""Exact brute force of a sequential fair cost-sharing game (n players, order = list order).
strategies[i] = list of frozensets of resource names; cost = dict resource -> Fraction.
SPE outcomes with ALL tie-breaks and free off-path selection: outcome o (via s at node) is SPE-consistent iff
cost_k(o) <= max_{o' in O(s')} cost_k(o') for every deviation s' (off-path continuation may be any SPE of that subgame)."""
import itertools, random
from fractions import Fraction as F
def user_cost(strategies, cost, prof):
    cnt={}
    for s in prof:
        for r in s: cnt[r]=cnt.get(r,0)+1
    pc=[sum(cost[r]/cnt[r] for r in s) for s in prof]
    return pc, sum(cost[r] for r in cnt)
def spe_outcomes(strategies, cost, prefix=()):
    k=len(prefix); n=len(strategies)
    if k==n: return {prefix}
    O={s:spe_outcomes(strategies,cost,prefix+(s,)) for s in range(len(strategies[k]))}
    def pk(o): return user_cost(strategies,cost,[strategies[i][o[i]] for i in range(n)])[0][k]
    mx={s:max(pk(o) for o in O[s]) for s in O}
    res=set()
    for s in O:
        for o in O[s]:
            if all(pk(o)<=mx[t] for t in O): res.add(o)
    return res
def opt_cost(strategies,cost):
    return min(user_cost(strategies,cost,[strategies[i][p[i]] for i in range(len(strategies))])[1]
               for p in itertools.product(*[range(len(s)) for s in strategies]))
def worst_ratio(strategies,cost):
    O=spe_outcomes(strategies,cost); opt=opt_cost(strategies,cost)
    w=max((user_cost(strategies,cost,[strategies[i][o[i]] for i in range(len(strategies))])[1],o) for o in O)
    return w[0]/opt, w[1], opt
def random_game(n,ks,nres,maxc,rng):
    res=['r%d'%i for i in range(nres)]; cost={r:F(rng.randint(0,maxc),rng.choice([1,2,3,4])) for r in res}
    strat=[[frozenset(r for r in res if rng.random()<0.4) for _ in range(ks[i])] for i in range(n)]
    return strat,cost
if __name__=="__main__":
    import sys
    # extremal n=2 instance: P1 single strategy {x}; P2: {x} or {y}
    st=[[frozenset({'x'})],[frozenset({'x'}),frozenset({'y'})]]; c={'x':F(1),'y':F(1,2)}
    print("extremal:",worst_ratio(st,c))
    c={'x':F(1),'y':F(1,2)-F(1,100)}; print("perturbed (strict BR):",worst_ratio(st,c))
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); mx=F(0); N=int(sys.argv[2]) if len(sys.argv)>2 else 20000
    for it in range(N):
        n=2; ks=[rng.randint(1,4),rng.randint(1,4)]
        st,c=random_game(n,ks,rng.randint(2,6),6,rng)
        try: r=worst_ratio(st,c)
        except ZeroDivisionError: continue
        if r[0]>mx: mx=r[0]; print(it,mx,float(mx),ks)
    print("random n=2 games:",N,"max ratio",mx)
