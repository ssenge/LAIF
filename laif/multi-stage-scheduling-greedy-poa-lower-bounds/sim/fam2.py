from sim import greedy
from fractions import Fraction as Q
for k,r in [(5,2),(10,3),(17,4),(26,5),(101,10)]:
    v=Q(1+r); N=2000; e=Q(r,N); sp=[Q(1)]+[v]*(k-1); mm=[1]*k
    sizes=[e]*N+[Q(1)]
    g=greedy(sizes,mm,sp); f=greedy([Q(1)]+[e]*N,mm,sp)
    print("k",k,"r",r,"ratio",float(g/f),"formula",1+(r/(1+r))**2)
