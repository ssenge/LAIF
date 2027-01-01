"""Checks the oscillation bound in the acceptance analysis of Theorem 2 on paths with interleaved groups of ports, by exact dynamic programming."""
import itertools, random, math
random.seed(11); TAU=3-2*2**.5
def side(d):
    if d==0 or random.random()<.35: return []
    return [side(d-1) for _ in range(random.randint(1,3))]
def vec(children):            # (A,B,C) of an unpinned subtree root
    A=B1=B2=1.0
    for ch in children:
        a,b,c=vec(ch); A*=b+c; B1*=a+b; B2*=b
    return (A,B1-B2,B2)
PIN={'in':(1,0,0),'outext':None,'outint':(0,1,0)}
def f_path(N,sides,pins):
    # DP along path p_0..p_N rooted at p_N; state weights (A,B,C) with pins applied at p_i
    m=None
    for i in range(N+1):
        ch=[vec(s) for s in sides[i]]+([m] if m is not None else [])
        A=B1=B2=1.0
        for a,b,c in ch: A*=b+c; B1*=a+b; B2*=b
        A,B,C=A,B1-B2,B2
        p=pins.get(i)
        if p=='in': B=C=0.0
        elif p=='outint': A=0.0
        elif p=='outext': A=0.0; B,C=B+C,0.0      # externally dominated: counts as dominated
        m=(A,B,C)
    A,B,C=m; return A+B                          # root p_N unpinned, must be dominated internally
for trial in range(6):
    d=random.choice([15,20,25]); N=2*d+6
    sides=[[side(2) for _ in range(random.randint(0,2))] for _ in range(N+1)]
    G1=[0,2,2*d,2*d+2]; G2=[d,d+2]; ports=G1+G2
    opts=('in','outext','outint'); vals={}
    for x in itertools.product(opts,repeat=len(ports)):
        vals[x]=f_path(N,sides,dict(zip(ports,x)))
    def marg(idx):
        g={}
        for x,v in vals.items(): k=tuple(x[i] for i in idx); g[k]=g.get(k,0)+v
        return g
    g1=marg(range(4)); g2=marg(range(4,6))
    logs=[math.log(v/(g1[x[:4]]*g2[x[4:]])) for x,v in vals.items() if g1[x[:4]]>0 and g2[x[4:]]>0]
    assert all(vals[x]>0 for x in vals if g1[x[:4]]>0 and g2[x[4:]]>0)   # support factorizes
    osc=max(logs)-min(logs); q=(d-5)//5
    bound=2*8*math.log(2)*TAU**(q-1)
    assert osc<=bound, (d,osc,bound)
    print('d=%d osc=%.2e bound=%.2e'%(d,osc,bound))
