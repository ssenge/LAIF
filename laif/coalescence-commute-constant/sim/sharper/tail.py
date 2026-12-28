# Lemma 10 for s>=2 in exact fractions: phi=Y/(X-1), Y=2f'-1, X=(uf)'.
from fractions import Fraction as Q
f=[Q(x) for x in '1 1/2 11/50 53/100 0 0 9/25 1/10'.split()]
def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(*L): return [sum((l[i] for l in L if i<len(l)),Q(0)) for i in range(max(map(len,L)))]
def sc(c,a): return [c*x for x in a]
def der(a): return [i*x for i,x in enumerate(a)][1:]
def comp(a,h,w):                     # a(h+w x)
    r=[Q(0)]
    for x in a[::-1]: r=add(mul(r,[h,w]),[x])
    return r
val=lambda a,x:sum(y*x**i for i,y in enumerate(a))
Y=sc(2,der(f));Y[0]-=1;Z=[(i+1)*x for i,x in enumerate(f)];Z[0]-=1        # Z=X-1
assert Y[0]==Z[0]==0;Y,Z=Y[1:],Z[1:]                                      # phi=Y/Z after division by u; Z>0 on [0,oo)
assert min(Z)>=0 and Z[0]>0
P=add(mul(der(Y),Z),sc(-1,mul(Y,der(Z))))                                 # phi'=P/Z^2
c=comp(P,Q(3,2),Q(1));print('phi decreasing on [3/2,oo): all coefficients of P(3/2+x) < 0:',max(c)<=0 and c[0]<0,[float(x) for x in c]);assert max(c)<=0
print('phi(2) =',val(Y,Q(2))/val(Z,Q(2)),float(val(Y,Q(2))/val(Z,Q(2))));assert val(Y,Q(2))/val(Z,Q(2))<Q(85,100)
d=add(Y,sc(-Q(85,100),Z))                                                 # d>=0 on [0,3/2] means phi>=0.85
def pos(d,a,b):                      # lower bound by monotone parts, bisection
    lo=sum(x*(a if x>0 else b)**i for i,x in enumerate(d))
    return 1 if lo>0 else (pos(d,a,(a+b)/2)+pos(d,(a+b)/2,b))
print('phi>17/20 on [0,3/2]: cells',pos(d,Q(0),Q(3,2)))
T=add(sc(Q(3,2),mul(Z,Z)),sc(-1,mul(Y,Z)),P);c=comp(T,Q(2),Q(1));print("coefficients of (3/2-phi+phi')Z^2 at 2+x:",[float(x) for x in c]);assert min(c)>=0 and c[0]>0
dl=Q(85,100)-val(Y,Q(2))/val(Z,Q(2));X=lambda u:1+u*val(Z,u)
e=dl*X(Q(205,100))+20*dl;print('loss on the ramp [2,2.05]: delta',float(dl),'delta X(2.05)+20 delta =',float(e));assert e<Q(21,100)
