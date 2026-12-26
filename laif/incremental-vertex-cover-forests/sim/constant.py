"""Finite sum in the proof of Theorem 2, exact rational arithmetic. eta = 1/q, blocks of at most 2h vertices."""
from fractions import Fraction as F
from math import comb
def P(k,s,h):
    """Upper bound for Pr[2k-|C| <= s] at OPT = k, formula (2)."""
    g=F(k,2)-F(4*k//(2*h+1),2); need=2*(g-s); w=min(s-1,h)
    if need<=0: return F(1)
    best=F(0); n1=0
    while True:                                    # n1 blocks with |d| <= w, n2 larger ones
        rest=need-w*n1; n2=max(0,-(-rest//h))
        best=max(best,F(sum(comb(n1,i) for i in range(s)),2**(n1+n2)))
        if rest<=0 or w==0: return min(F(1),best)
        n1+=1
def total(q,h,K):
    t=F(0)
    for k in range(q+1,K+1):
        t+=P(k,-(-k//q)-1,h)
        if t>=1: break
    return t
if __name__=="__main__":
    for h in (3,4,5,6):
        q=next(q for q in range(5,200) if total(q,h,600)<1); print("L",2*h,"smallest q up to K=600:",q)
    s=total(31,4,1000); print("h=4, q=31, k<=1000:",float(s)); assert s<F(794,1000)
