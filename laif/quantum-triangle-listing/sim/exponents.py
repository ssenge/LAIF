from fractions import Fraction as F
def E(alpha, x):
    # exponent of n for t=n^x: sampling main term + per-edge Grover term
    main = alpha + x*(1-alpha/3)
    grover = F(1,2) + x
    count = max(1-x/6, F(3,2)-x/2)  # HM19 estimate, only needed if t unknown
    return max(main, grover), main, grover, count
a0=F(5,4); d=F(1,7328)  # delta of the finder in [2]
jp=lambda x: max(F(5,4)+F(7,12)*x, F(7,6)+F(7,9)*x)
assert jp(1)==F(35,18)
for name,a in [("alpha=5/4",a0),("alpha=5/4-1/7328",a0-d)]:
    e,m,g,c=E(a,1)
    assert m==1+2*a/3 and g==F(3,2) and c<=m and e==m
    print(name,"x=1 exponent",e,float(e),"vs 35/18",float(F(35,18)),"gain",float(F(35,18)-e))
assert E(a0,1)[0]==F(11,6)
assert E(a0-d,1)[0]==F(11,6)-F(2,3)*d==F(11,6)-F(1,10992)
# optimum over p=n^{-q}: cost exps  (3q + alpha(1-q)) and (x + alpha(1-q)); equal at q=x/3
for q in [F(k,60) for k in range(0,61)]:
    x=F(1)
    c=max(3*q+a0*(1-q), x+a0*(1-q))
    assert c>=E(a0,1)[0]
assert 3*(F(1,3))+a0*F(2,3)==E(a0,1)[0]
# when is main >= grover:
for x in [F(k,10) for k in range(1,25)]:
    assert E(a0,x)[1]>=E(a0,x)[2] or x>F(9,5), x
print("ok; crossover x where main=grover:", (F(1,2)-a0)/(1-a0/3-1))
