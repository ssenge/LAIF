"""Independent exact check. Every word is turned into real release times; ended/alive sets, freezing and
optima are computed from those times (not from the d-values). All arithmetic in integers."""
import json,sys,collections
from fractions import Fraction as Fr
ONE=1<<400
class Node: pass
def build(par,d,m,sc):
    n=Node(); n.par=par; n.kids={}
    if par is None:
        assert (d,m)==(0,sc); n.t=[0]; n.m=[m]; n.F=[0,0]; n.var=[('v',id(n),1)]; n.al=[1]; n.d=0; n.keep=n; return n
    t=par.t; i=len(t)+1
    assert type(d) is int and type(m) is int and m>0 and par.d<=d<i
    lo=t[-1]
    if d: lo=max(lo,t[d-1]+ONE)
    hi=t[d]+ONE if d<i-1 else lo+ONE       # d<i-1: job d+1 is old and must still run
    x=(lo+hi)//2; assert lo<x<hi
    n.t=t+[x]; n.m=par.m+[m]; n.d=d
    ended=[j for j in range(1,i) if n.t[j-1]+ONE<=x]; assert ended==list(range(1,d+1))
    # optimum of new jobs only (job 1 = old, no credit): best predecessor by real times
    best=0
    for j in range(2,i):
        if n.t[j-1]+ONE<=x: best=max(best,par.F[j])
    n.F=par.F+[max(par.F[-1],best+m)]
    n.al=[j for j in range(1,i+1) if j not in set(ended)]
    n.var=[par.var[j-1] if j<=d else ('v',id(n),j) for j in range(1,i+1)]
    return n
def run(fn):
    C=json.load(open(fn)); sc=C['scale']; D=C['D']; root=None; nodes=[]
    co=collections.defaultdict(int); rhs=0; cc=0; cs=0; cnt=collections.Counter(); seen=set(); wm=[10**9,0]; md=0
    for w,kind,p,q in C['mult']:                          # all coefficients multiplied by sc*D
        assert type(q) is int and q>0
        if root is None: root=build(None,*w[0],sc); nodes.append(root)
        assert tuple(w[0])==(0,sc); n=root
        for d,m in w[1:]:
            if (d,m) not in n.kids: n.kids[(d,m)]=build(n,d,m,sc); nodes.append(n.kids[(d,m)])
            n=n.kids[(d,m)]
        i=len(w); cnt[kind]+=1; wm=[min(wm[0],min(n.m)),max(wm[1],max(n.m))]; md=max(md,n.d)
        if kind=='mono':
            assert 1<=p<i; co[n.par.var[p-1]]+=q*sc; co[n.var[p-1]]-=q*sc
        elif kind=='cap':
            cc+=q*sc
            for j in n.al: co[n.var[j-1]]-=q*sc
        elif kind=='opt':
            assert i>1; rhs+=q*n.F[i]; cs-=q*sc
            for v,m in zip(n.var,n.m): co[v]+=q*m
        elif kind=='short':
            tau=max(n.t[p-1]+ONE,n.t[-1]); e=sum(t+ONE<=tau for t in n.t); assert e==p<i and p>=1
            x=max(n.m[p:]); rhs+=q*n.F[p]; cs+=q*(x-sc)
            for v,m in zip(n.var[:p],n.m): co[v]+=q*m
        else: raise ValueError(kind)
    pos=sum(v for v in co.values() if v>0); T=cc+pos; assert T>0
    A,B=Fr(rhs,T),Fr(-cs,T)
    print(fn[-11:],dict(cnt),'tree nodes',len(nodes),'vars',len(co),'max d',md,'weights',wm[0]/sc,wm[1]/sc,
      'cap coef %.6g residual positive h %.3g'%(cc/sc/D,pos/sc/D),'A %.9f B %.9f'%(A,B)); return A,B,nodes
if __name__=='__main__':
    b='/Users/sebastian.senge/Documents/src/Research/LAIF/main/tmp/ClassicOnline/q9_intervals/'
    a1,b1,_=run(b+'cert_a.json'); a2,b2,_=run(b+'cert_b.json')
    assert b1<0<b2; s=(a1-a2)/(b2-b1); v=a1+b1*s
    print('cross s %.9f c %.10f'%(s,v),'>=1.69625:',v>=Fr(169625,100000),'>1.693149:',v>Fr(1693149,10**6))
