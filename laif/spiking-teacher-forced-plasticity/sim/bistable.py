"""Bistable example after Corollary 8: attracting solution, failure from equal weights."""
from itertools import permutations
P=[(1,1,0,1),(1,0,1,0)]; N=[(1,0,0,1),(0,0,1,0)]; eta=.2
def run(w,order,ep=4000):
    w=list(w)
    for _ in range(ep):
        for x in order:                      # only positive trials have a teacher spike
            w=[v+eta*v*(v-.5)*(1-v) if z else v for v,z in zip(w,x)]
    return w
ok=lambda w: all(sum(a*b for a,b in zip(w,x))>1.5 for x in P) and all(sum(a*b for a,b in zip(w,x))<1.5 for x in N)
for o in permutations(P):
    assert ok((1,1,1,0)) and run((1,1,1,0),o,1)==[1,1,1,0]
    w=run((.8,.9,.7,.3),o); assert ok(w) and max(abs(a-b) for a,b in zip(w,(1,1,1,0)))<1e-6
    for c in (.1,.4,.5,.6,.95):
        w=run((.9,.9,c,c),o); assert w[2]==w[3] and not ok(w)
print("bistable example passes")
