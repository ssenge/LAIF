# Family 1 (m >= 2): ratio of the greedy makespan (job J last) to a feasible schedule (J first) against 2 - 1/H.
from sim import greedy
from fractions import Fraction as Q
def fam1(m,k,N):
    H=1+(m-1)*(k-1); e=Q(H-1,N)
    sp=[Q(1)]+[Q(1,m-1)]*(k-1); mm=[1]+[m]*(k-1)
    sizes=[e]*N+[Q(1)]           # J last
    g=greedy(sizes,mm,sp); f=greedy([Q(1)]+[e]*N,mm,sp)   # J first (feasible)
    return g,f,g/f,Q(2)-Q(1,H)
for m,k,N in [(2,3,300),(2,4,600),(3,3,600),(2,6,1000)]:
    g,f,r,t=fam1(m,k,N); print("fam1 m,k",m,k,"greedy",float(g),"feasible",float(f),"ratio",float(r),"target 2-1/H",float(t),"previous 2-1/m",2-1/m)
