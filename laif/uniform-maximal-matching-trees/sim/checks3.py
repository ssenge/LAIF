"""Oscillation bound of Theorem 2 on a path with interleaved groups of ports, by exact recursion;
also checks that supports factorize (Lemma 2.2)."""
import itertools, random, math
from checks import msg, PIN
random.seed(11); TAU=3-2*2**.5
def side(d):
    ch=[] if d==0 or random.random()<.35 else [side(d-1) for _ in range(random.randint(1,3))]
    return msg(ch)
def f_path(N,sides,pins):
    m=None
    for i in range(N+1):
        ch=list(sides[i])+([m] if m is not None else [])+([PIN[pins[i]]] if i in pins else [])
        m=msg(ch)
    return m[1]                     # root p_N has no parent: no requirement
for trial in range(6):
    d=random.choice([15,20,25]); N=2*d+6
    sides=[[side(2) for _ in range(random.randint(0,2))] for _ in range(N+1)]
    G1=[0,2,2*d,2*d+2]; G2=[d,d+2]; ports=G1+G2
    vals={x:f_path(N,sides,dict(zip(ports,x))) for x in itertools.product('mfr',repeat=len(ports))}
    def marg(idx):
        g={}
        for x,v in vals.items(): k=tuple(x[i] for i in idx); g[k]=g.get(k,0)+v
        return g
    g1=marg(range(4)); g2=marg(range(4,6))
    good=[x for x in vals if g1[x[:4]]>0 and g2[x[4:]]>0]
    assert all(vals[x]>0 for x in good)          # supports factorize (Lemma 2.2)
    logs=[math.log(vals[x]/(g1[x[:4]]*g2[x[4:]])) for x in good]
    osc=max(logs)-min(logs); q=(d-3)//5          # d-3 non-port vertices between ports of distinct groups
    bound=2*8*math.log(2)*TAU**(q-1)
    assert osc<=bound,(d,osc,bound)
    print('d=%d osc=%.2e bound=%.2e'%(d,osc,bound))
