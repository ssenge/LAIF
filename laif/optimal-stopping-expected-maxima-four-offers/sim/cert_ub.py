# exact rational upper bound for the one-mean game n=4. usage: cert_ub.py make sol.pt out.json | check out.json (check: stdlib only)
import sys,json
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
def check(d):
    D=d['D'];x=[Fr(a,D) for a in d['x']];pi=[Fr(a,D) for a in d['pi']];P=[[Fr(a,D) for a in r] for r in d['P']];K=len(x);m=len(pi)
    assert x[0]>=0 and all(a<b for a,b in zip(x,x[1:])) and sum(pi)==1 and min(pi)>=0 and all(sum(r)==1 and min(r)>=0 for r in P)
    h=[]
    for r in P:
        F=Fr(0);M=Fr(0)
        for k in range(K): M+=x[k]*((F+r[k])**4-F**4);F+=r[k]
        assert F==1 and M<=1; h.append((1-M)/4)
    # value of state (multiset of rejected offers), unnormalised posterior weights w_i
    from functools import lru_cache
    @lru_cache(None)
    def V(H):
        w=list(pi)
        for k in H: w=[a*r[k] for a,r in zip(w,P)]
        s=sum(a*b for a,b in zip(w,h))
        for k in range(K):
            acc=x[k]*sum(a*r[k] for a,r in zip(w,P)); s+=max(acc,V(tuple(sorted(H+(k,))))) if len(H)<3 else acc
        return s
    return V(())
if sys.argv[1]=='make':
    import torch
    x,w,P=torch.load(sys.argv[2],weights_only=False);D=10**7;x=list(map(float,x))
    keep=[i for i,a in enumerate(w) if a>1e-7];pi=[round(float(w[i])/sum(float(w[j]) for j in keep)*D) for i in keep];pi[0]+=D-sum(pi)
    R=[]
    for i in keep: r=[round(float(a)*D) for a in P[i]];r[0]=0;s=sum(r);r[0]=D-s if D>=s else 0;j=max(range(1,len(r)),key=lambda j:r[j]);r[j]+=D-sum(r);R.append(r)
    # scale x slightly down so that every M_i<=1
    d=dict(D=D,x=[int(a*D*(1-3e-7)) for a in x],pi=pi,P=R)
    json.dump(d,open(sys.argv[3],'w'))
    print(len(keep),'laws',len(x),'points')
d=json.load(open(sys.argv[-1]));v=check(d);print('Bayes value',float(v));print('< 0.80113:',v<Fr(80113,100000),' < 0.801127:',v<Fr(801127,1000000),' < 0.80112616:',v<Fr(80112616,10**8))
