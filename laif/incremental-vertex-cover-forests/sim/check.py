"""Exact check (integers only) of the 17-vertex instance of Theorem 1. Two separate feasibility tests."""
from itertools import combinations
from fractions import Fraction as Fr

# is ratio num/den possible? smallest covers by enumeration, chains by closure over all supersets
def best_excess(E, num=3, den=2):
    V=sorted({x for e in E for x in e}); ix={v:i for i,v in enumerate(V)}; n=len(V)
    e=[(1<<ix[a])|(1<<ix[b]) for a,b in E]; pc=[bin(s).count('1') for s in range(1<<n)]
    cov=list(range(1<<n)); alive=bytearray(1<<n); alive[0]=1; opts=[]
    for m in e:
        cov=[s for s in cov if s&m]; opt=min(pc[s] for s in cov); opts.append(opt)
        for i in range(n):
            b=1<<i
            for s in range(1<<n):
                if s&b and alive[s^b]: alive[s]=1
        new=bytearray(1<<n)
        for s in cov:
            if alive[s] and den*pc[s]<=num*opt: new[s]=1
        alive=new
        if not any(alive): return False,opts
    return True,opts
E=[("r","a"),("r","b"),
   ("a","a1"),("b","b1"),("c","d"),("c","e"),("a","d"),("b","f"),
   ("e","e1"),("d","d1"),("g","h"),("f","g"),
   ("f","f1"),("h","h1"),("b1","b2"),("a1","a2")]
V=sorted({x for e in E for x in e})
assert len(V)==17 and len(set(map(frozenset,E)))==16
# tree: connected with |V|-1 edges
seen={"r"}
while True:
    new={y for e in E for x,y in (e,e[::-1]) if x in seen}-seen
    if not new: break
    seen|=new
assert seen==set(V)
def covers(C,t): return all(u in C or v in C for u,v in E[:t])
def tau(t): return next(k for k in range(18) if any(covers(set(c),t) for c in combinations(V,k)))
opt=[0]+[tau(t) for t in range(1,17)]
print("OPT_t:",opt[1:])
assert (opt[2],opt[8],opt[12],opt[16])==(1,3,5,7)
for t,C in {2:"r",8:"a b c",12:"a b d e g",16:"r a1 b1 d e f h"}.items():
    assert covers(set(C.split()),t) and len(C.split())==opt[t]
# test 1: closure over all supersets, thresholds 3/2 and just below / at 11/7
assert best_excess(E,3,2)[0] is False
assert best_excess(E,11*1000-1,7*1000)[0] is False
assert best_excess(E,11,7)[0] is True
# test 2: exact min over all chains of max_t |C_t|/OPT_t, adding an endpoint only when the new edge is uncovered
S={frozenset():Fr(0)}
for t,(u,v) in enumerate(E,1):
    T={}
    for C,m in S.items():
        for D in ([C] if u in C or v in C else [C|{u},C|{v}]):
            q=max(m,Fr(len(D),opt[t])); T[D]=min(q,T.get(D,q))
    S=T
best=min(S.values()); print("best ratio of this instance:",best); assert best==Fr(11,7)
