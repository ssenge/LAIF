"""Exact worst pair ratio of deterministic Counter(l) in P^d (each access raises the item's counter mod l; at 0 it moves to the front).
Pair state: (order, c0, c1, e), e = clipped difference of work functions. Max ratio cost/inc over cycles, by a
Bellman test for a positive cycle of cost - R*inc (integers after scaling)."""
import sys
from fractions import Fraction as F
import numpy as np
def graph(d,l):
    # start: order 0 (item 0 first), counters 0, e = w(1 first)-w(0 first)=d
    st=[(0,0,0,d)]; ix={st[0]:0}; E=[[],[]]
    for o,a,b,e in st:
        for z in (0,1):
            cost=int(o!=z); c=[a,b]; c[z]=(c[z]+1)%l; o2=o
            if c[z]==0 and o!=z: o2=z; cost+=d
            # request z costs 1 in the order with other item first; w0 = item 0 first, w1 = item 1 first, e=w1-w0
            if z==0: e2=min(e+1,d); inc=int(e<0)
            else: e2=max(e-1,-d); inc=int(e>0)
            # growth of min(w0,w1)
            n=(o2,c[0],c[1],e2)
            if n not in ix: ix[n]=len(st); st.append(n)
            E[z].append((ix[n],cost,inc))
    return len(st),np.array(E)
def pos(n,E,R,it):
    W=[E[z][:,1]*R.denominator-R.numerator*E[z][:,2] for z in (0,1)]; V=np.zeros(n,dtype=np.int64); T=[E[0][:,0],E[1][:,0]]
    for k in range(it):
        N=np.maximum(np.maximum(W[0]+V[T[0]],W[1]+V[T[1]]),0)
        if (N==V).all(): return False
        V=N
    return True      # not settled within it steps
if __name__=="__main__":
    for d in map(int,sys.argv[1:]):
        best=None
        for l in range(max(1,int(.45*d)),int(1.35*d)+2):
            n,E=graph(d,l); lo,hi=2.5,5.6
            if best and pos(n,E,F(int(best[0]*1000),1000),6000): continue
            for _ in range(10):
                m=(lo+hi)/2
                if pos(n,E,F(int(m*1000),1000),6000): lo=m
                else: hi=m
            if best is None or hi<best[0]: best=(hi,l)
        print(d,"best l",best[1],"pair ratio about",round(best[0],3),flush=True)
