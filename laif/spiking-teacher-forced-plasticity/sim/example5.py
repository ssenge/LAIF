"""Exact check of the task with 5 inputs in proofs/PROOFS.md, Section 3."""
from itertools import combinations
from fractions import Fraction as F
R=(1,2,3,4)
vec=lambda s: tuple(int(i in s) for i in range(5))
# multiplicities make every input equally active inside each class
P=[vec({0,i}) for i in R]+[vec(set(R))]*3
N=[vec({0})]*3+[vec(set(c)) for c in combinations(R,3)]
dot=lambda w,x: sum(a*b for a,b in zip(w,x))
# separable with positive weights
w=(3,1,1,1,1); th=F(7,2)
assert all(dot(w,x)>th for x in P) and all(dot(w,x)<th for x in N)
# equal class counts for every input
cp=[sum(x[i] for x in P) for i in range(5)]; cn=[sum(x[i] for x in N) for i in range(5)]
print("active in positives",cp,"of",len(P),"| in negatives",cn,"of",len(N))
assert len(set(cp))==1 and len(set(cn))==1
# equal weights c fail: need 2c>th (pair), 3c<th (triple), c<th, 4c>th
# 2c>3c forces c<0, then c>2c>th contradicts c<th
assert vec({0,1}) in P and vec({1,2,3}) in N and vec({0}) in N
for c in [F(k,20) for k in range(-100,101)]:
    lo=max(c*sum(x) for x in N); hi=min(c*sum(x) for x in P); assert not lo<hi
# control: with error feedback the perceptron rule learns the task from zero
v=[0]*5; b=0; err=0
for ep in range(10000):
    bad=0
    for x,y in [(x,1) for x in P]+[(x,-1) for x in N]:
        if y*(dot(v,x)-b)<=0: v=[a+y*z for a,z in zip(v,x)]; b-=y; bad+=1
    err+=bad
    if not bad: break
assert not bad; print("perceptron: weights",v,"threshold",b,"updates",err)
