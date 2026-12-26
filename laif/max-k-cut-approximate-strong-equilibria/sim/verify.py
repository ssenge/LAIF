"""Exact verifier (integers/Fractions only). usage: verify.py inst.json  with {"k":3,"W":[[int]]}.
Prints the exact min over colourings s of max over s' (not a renaming of s) of min_{v:s'_v!=s_v} u_v(s')/u_v(s)."""
import sys,json,itertools
from fractions import Fraction as F
def value(W,k):
    n=len(W);allc=list(itertools.product(range(k),repeat=n))
    def cid(s):
        m={};return tuple(m.setdefault(x,len(m)) for x in s)
    U={s:tuple(sum(W[i][j] for j in range(n) if s[i]!=s[j]) for i in range(n)) for s in allc}
    worst=None;cnt=0
    for s in allc:
        if cid(s)!=s: continue
        cnt+=1;us=U[s];bn,bd=0,1;arg=None          # best ratio bn/bd so far
        for d in allc:
            ud=U[d];mn=None
            for i in range(n):
                if d[i]!=s[i]:
                    if us[i]==0:
                        if ud[i]==0: mn=(0,1);break
                        continue                    # infinite ratio
                    if ud[i]*bd<=bn*us[i]: mn=(0,1);break
                    if mn is None or ud[i]*mn[1]<mn[0]*us[i]: mn=(ud[i],us[i])
            else:
                if d==s or cid(d)==s: continue
                if mn is None: mn=(10**9,1)
                bn,bd=mn;arg=d
        r=F(bn,bd)
        if worst is None or r<worst[0]: worst=(r,s,arg)
    return worst,cnt
if __name__=="__main__":
    z=json.load(open(sys.argv[1]));W=z["W"]
    assert all(isinstance(x,int) and x>=0 for r in W for x in r) and all(W[i][j]==W[j][i] and W[i][i]==0 for i in range(len(W)) for j in range(len(W)))
    (r,s,d),c=value(W,z.get("k",3));print("colourings up to renaming:",c,"| exact eps =",r-1,"=",float(r-1),"| tight at s =",s,"deviation",d)
