"""Exact check (integers/Fractions only, standard library). Each file proves  c >= A + B*sigma  for every sigma>=0;
two files with opposite signs of B prove c >= the crossing value.
Word: jobs 1..i, job 1 = pooled old mass (weight 1, no OPT credit), (d_i,m_i) as in the paper.
h(u,j)=mass of job j after word u; frozen once ended, so its name is (last prefix length at which j is alive before u ends it)."""
import json,sys
from fractions import Fraction as Q
from collections import defaultdict
def line(fn):
    C=json.load(open(fn));sc=C['scale'];D=C['D'];coef=defaultdict(Q);b=Q(0);jobs=0
    for w,kind,p,q in C['mult']:
        assert q>0; q=Q(q,D);i=len(w);jobs=max(jobs,i);m=[Q(x,sc) for _,x in w]
        assert w[0]==[0,sc]
        assert all(0<=w[t][0]<=t and w[t][1]>0 for t in range(i)) and all(w[t][0]<=w[t+1][0] for t in range(i-1))
        def h(L,j):              # variable of job j (1-based) after prefix of length L: frozen after last t<=L with d_t<j
            t=max(t for t in range(j,L+1) if w[t-1][0]<j); return tuple(map(tuple,w[:t])),j
        opt=[Q(0)]*(i+1)
        for t in range(2,i+1): opt[t]=max(opt[t-1],opt[w[t-1][0]]+m[t-1])
        if kind=='mono':         # h(u',j)-h(u,j)>=0, j<i
            assert 1<=p<i; coef[h(i-1,p)]+=q; coef[h(i,p)]-=q
        elif kind=='cap':        # c - sum_{alive} h >=0
            coef['c']+=q
            for j in range(w[-1][0]+1,i+1): coef[h(i,j)]-=q
        elif kind=='opt':        # sum_all m h - sigma >= OPT_i
            assert p==i>1; b+=q*opt[i]; coef['s']-=q
            for j in range(1,i+1): coef[h(i,j)]+=q*m[j-1]
        elif kind=='short':      # sum_{j<=e} m h + (x-1) sigma >= OPT_e , x = max weight of e+1..i
            assert max(w[-1][0],1)<=p<i; b+=q*opt[p]; coef['s']+=q*(max(m[p:])-1)
            for j in range(1,p+1): coef[h(i,j)]+=q*m[j-1]
        else: raise ValueError
    s=coef.pop('s',Q(0)); tot=coef.pop('c')+sum((v for v in coef.values() if v>0),Q(0))   # every h<=c
    assert tot>0
    print(fn,'multipliers',len(C['mult']),'longest word',jobs,' c >= %.8f %+.8f*sigma'%(b/tot,-s/tot)); return b/tot,-s/tot
(a1,b1),(a2,b2)=line(sys.argv[1]),line(sys.argv[2])
assert b1<0<b2
lam=b2/(b2-b1); v=lam*a1+(1-lam)*a2
print('crossing sigma %.6f'%((a1-a2)/(b2-b1)),' certified c >= %.8f'%v,' exact test c>=1.696:',v>=Q(1696,1000))
