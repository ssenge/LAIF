"""1) exact check of the 7/4 lower-bound tree (rationals, all ALG responses, explicit OPT by search)
2) exhaustive + random test of algorithm B: bins <= 2*OPT-1, pairwise loads, purity of even E-bins, conversions."""
from fractions import Fraction as F
from functools import lru_cache
import random,sys,time
CAP=1
def opt(items,cap):  # items: tuple of (size,type) type E,L,P ; exact
    items=tuple(sorted(items,reverse=True))
    @lru_cache(None)
    def f(rest):
        if not rest: return 0
        a,r=rest[0],rest[1:]; best=[10**9]
        # enumerate maximal-or-not subsets joined with a
        seen=set()
        def g(i,left,ty,keep):
            if i==len(r):
                k=tuple(keep)
                if k not in seen: seen.add(k); best[0]=min(best[0],1+f(k))
                return
            s,t=r[i]
            if s<=left and not ({t}|ty)>={'E','P'}: g(i+1,left-s,ty|{t},keep)
            if not(i and r[i]==r[i-1] and keep and keep[-1]==r[i] and False): g(i+1,left,ty,keep+[r[i]])
        g(0,cap-a[0],frozenset(a[1]),[]); return best[0]
    return f(items)
# ---- lower bound
d=F(1,100); u=(1-d)/14
E,L,P='E','L','P'
def feasible(bins,items):
    assert sorted(x for b in bins for x in b)==sorted(items)
    for b in bins: assert sum(x[0] for x in b)<=1 and not {'E','P'}<=set(x[1] for x in b)
    return len(bins)
eps=F(1,1000); pre=[(eps,E),(d,L),(1-eps,E)]
Eb=[(eps,E),(1-eps,E)]; g=(d,L); q=lambda *a:[(x*u,P) for x in a]
cert={ # sequence of phase-2 units -> OPT packing
 (1,)*11:[Eb,[g]+q(*[1]*11)],
 (1,)*11+(4,4):[Eb,[g]+q(4,4,*[1]*6),q(*[1]*5)],
 (1,)*11+(4,4,1):[Eb,[g]+q(4,4,*[1]*6),q(*[1]*6)],
 (1,)*11+(4,4,7,8,8):[Eb,[g]+q(8,4,1,1),q(8,4,1,1),q(7,*[1]*7)],
 (1,)*11+(4,4,1,11,11):[Eb,[g]+q(11,1,1,1),q(11,1,1,1),q(4,4,*[1]*6)]}
for k in range(1,11): cert[(1,)*k]=[Eb,[g]+q(*[1]*k)]
def bound(seq):  # upper bound on OPT from an explicit packing (prefix of a certified one)
    return min((feasible(p,pre+q(*s)) for s,p in cert.items() if tuple(s[:len(seq)])==tuple(seq) or s==seq),default=99)
leaves=[]
def nxt(bins,seq):  # adversary strategy; bins = open phase-2 loads (units)
    n=len(seq)
    if n<11: return 1
    if n<13: return 4
    if (n==13 and len(bins)==2) or (n>13 and seq[13]==7): return {13:7,14:8,15:8}[n]
    return {13:1,14:11,15:11}[n]
def play(bins,seq):
    alg=2+len(bins)
    if seq and F(alg)>=F(7,4)*bound(seq): leaves.append((alg,bound(seq),seq)); return
    x=nxt(bins,seq)
    for i,b in enumerate(bins):
        if (b+x)*u<=1: play(bins[:i]+[b+x]+bins[i+1:],seq+(x,))
    play(bins+[x],seq+(x,))
assert eps+d<=1 and eps+d+(1-eps)>1 and 15*u>1 and d+14*u<=1
play([],())
print('LB leaves',len(leaves),'min ratio',min(F(a,b) for a,b,_ in leaves))
# FF tight at 2 : units of 1/300
def ff(seq,cap):
    c=[];o=[];ph=1
    for s,t in seq:
        if t=='P' and ph==1: ph=2; closed=[b for b in o if b[1]]; c+=closed; o=[b for b in o if not b[1]]
        for b in o:
            if b[0]+s<=cap: b[0]+=s; b[1]|=(t=='E'); break
        else: o.append([s,t=='E'])
    return len(c)+len(o)
ex=[(60,E),(145,L),(120,E),(96,L),(120,E),(59,P)]
print('FF example',ff(ex,300),opt(ex,300))
# ---- algorithm B
class B:
    def __init__(s,cap): s.cap=cap;s.Eb=[];s.Lb=[];s.closed=0;s.it=[];s.conv=0;s.ph=1
    def copy(s): t=B(s.cap);t.Eb=[b[:] for b in s.Eb];t.Lb=s.Lb[:];t.closed=s.closed;t.it=s.it[:];t.conv=s.conv;t.ph=s.ph;return t
    def n(s): return s.closed+len(s.Eb)+len(s.Lb)
    def key(s): return (s.ph,s.closed,tuple(map(tuple,s.Eb)),tuple(s.Lb),tuple(sorted(s.it)))
    def add(s,x,t,OPT):
        c=s.cap;s.it.append((x,t));K=len(s.Eb)
        if t=='P' and s.ph==1: s.ph=2;s.closed=K;s.Eb=[];K=0
        if t=='E':
            for b in s.Eb:
                if b[0]+x<=c: b[0]+=x; return
            if K==0:
                for i,l in enumerate(s.Lb):
                    if l+x<=c:
                        del s.Lb[i]; s.Eb.append([l+x,1 if l else 0]); s.conv+=K>0
                        assert K==0 or K%2==0; return
            s.Eb.append([x,0]); return
        for i,l in enumerate(s.Lb):
            if l+x<=c: s.Lb[i]+=x; return
        if t=='L':
            for i,b in enumerate(s.Eb):
                if i==K-1 and K%2==0: continue
                if b[0]+x<=c: b[0]+=x;b[1]=1; return
        s.Lb.append(x)
def check(b,o):
    assert b.n()<=2*o-1,(b.n(),o,b.it)
    for v in ([z[0] for z in b.Eb],b.Lb):
        w=sorted(v)[:2]; assert len(w)<2 or sum(w)>b.cap,b.it
    assert not(b.Eb and b.Lb) or b.Eb[0][0]+min(b.Lb)>b.cap
    K=len(b.Eb); assert K%2 or K==0 or b.Eb[-1][1]==0
worst={};oc={}
def O(it,cap):
    k=(cap,tuple(sorted(it)))
    if k not in oc: oc[k]=opt(k[1],cap)
    return oc[k]
def dfs(b,M,seen):
    k=b.key()
    if k in seen: return
    seen.add(k)
    for t in ('E','L','P') if b.ph==1 else ('P',):
        for x in range(1,b.cap+1):
            if sum(y for y,_ in b.it)+x>M*b.cap: break
            o=O(b.it+[(x,t)],b.cap)
            if o>M: continue
            c=b.copy();c.add(x,t,o);check(c,o);worst[o]=max(worst.get(o,0),c.n());dfs(c,M,seen)
for cap,M in ((3,2),(4,2),(5,2),(6,2),(3,3),(4,3)):
    s=set();t=time.time();dfs(B(cap),M,s);print('exhaustive cap',cap,'OPT<=',M,'states',len(s),'worst',worst,round(time.time()-t,1),flush=True)
random.seed(1);t=time.time();mc=0;runs=0
while time.time()-t<20:
    cap=random.choice([7,12,20,30,100]);b=B(cap);pool=[random.randint(1,cap*random.choice([1,2,3])//3) for _ in range(3)];m=random.randint(4,11);p=random.randint(0,m);pe=random.random()
    for i in range(m):
        x=min(cap,max(1,random.choice(pool)+random.randint(-1,1)));ty='P' if i>=p else ('E' if random.random()<pe else 'L')
        o=opt(tuple(b.it+[(x,ty)]),cap);b.add(x,ty,o);check(b,o);worst[o]=max(worst.get(o,0),b.n())
    mc=max(mc,b.conv);runs+=1
print('random runs',runs,'worst bins by OPT',worst)
