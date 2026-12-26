"""Exact upper bound on the ratio of every order-only rule with k samples per label (free order, n=2).
Finite list of instances (atoms top to bottom, rational masses, cut) with rational weights; the bound is weak duality:
max over rules of sum_i y_i (reward_i)/ (max_i) computed word by word. Standard library only for the check."""
import json, sys
from fractions import Fraction as F
from itertools import combinations
from math import factorial
def word_prob(word,lab,mass,cut=None,mark=None):
    """probability that iid letters fall in this order (times 1/(#0! #1!) removed by caller); letter `mark` above the cut"""
    n=len(word); d=[F(0)]*(n+1); d[0]=F(1)
    for i,(l,m) in enumerate(zip(lab,mass)):
        if cut is not None and i==cut:
            for s in range(mark+1): d[s]=F(0)
        e=d[:]
        for s in range(n):
            if d[s]:
                t=s; p=d[s]
                while t<n and word[t]==l:
                    t+=1; p=p*m/(t-s); e[t]+=p
        d=e
    return d[n]
def bound(k,cuts):
    words=[tuple(1 if i in s else 0 for i in range(2*k)) for s in combinations(range(2*k),k)]; f=factorial(k)**2
    G={}; const=F(0); tot=sum(y for *_,y in cuts)
    for lab,mass,c,y in cuts:
        assert sum(m for l,m in zip(lab,mass) if l==0)==1==sum(m for l,m in zip(lab,mass) if l==1) and min(mass)>=0 and y>=0
        a=sum(m for l,m in zip(lab[:c],mass[:c]) if l==0); b=sum(m for l,m in zip(lab[:c],mass[:c]) if l==1); q=y/tot/(a+b-a*b); memo={}
        for w in words:
            P=word_prob(w,lab,mass)*f
            for l in (0,1):
                o=b if l==0 else a; G[(w,l)]=G.get((w,l),F(0))+q*P*o
                for j in range(2*k+1):
                    ww=w[:j]+(l,)+w[j:]
                    if ww not in memo: memo[ww]=word_prob(ww,lab,mass)
                    G[(w,l,j)]=G.get((w,l,j),F(0))+q*f*(word_prob(ww,lab,mass,c,j)-o*memo[ww])
    return sum(max(G[(w,l)]+sum(max(F(0),G[(w,l,j)]) for j in range(2*k+1)) for l in (0,1)) for w in words)
if __name__=='__main__':
    C=json.load(open(sys.argv[1])); cuts=[(c['lab'],[F(a) for a in c['mass']],c['cut'],F(c['y'])) for c in C['cuts']]
    b=bound(C['k'],cuts); print(sys.argv[1],'k =',C['k'],'instances',len(cuts),'every order-only rule has ratio <=',float(b),' below 4/5:',b<F(4,5))
