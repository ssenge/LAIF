import sys, itertools, random
def rgs(m, maxk=None):
    def rec(pre, mx):
        if len(pre)==m: yield tuple(pre); return
        for c in range(mx+2):
            yield from rec(pre+[c], max(mx,c))
    yield from rec([0],0)
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
def aperiodic(P):
    m=len(P)
    return all(canon(P[:m-s])!=canon(P[s:]) for s in range(1,m//2+1))
def wit(P,w,fwd):
    m=len(P); R=lambda u,v:P[u]==P[v]
    sets=[]
    for s in range(1,w+1):
        W=set()
        for u in range(m):
            for v in range(u+1,m):
                if fwd:
                    if v+s<m and R(u,v)!=R(u+s,v+s): W.add((u,v))
                else:
                    if u-s>=0 and R(u,v)!=R(u-s,v-s): W.add((u,v))
        sets.append(frozenset(W))
    return sets
def minhit(sets):
    best=[len(sets)+1]
    def rec(un,k):
        if not un: best[0]=min(best[0],k); return
        if k+1>=best[0]: return
        s=min(un,key=len)
        for e in s:
            rec([t for t in un if e not in t],k+1)
    rec([s for s in sets],0)
    return best[0]
def run(m):
    worst=(0,None); cnt=0
    for P in rgs(m):
        if not aperiodic(P): continue
        cnt+=1
        w=m//2
        f=minhit(wit(P,w,True)); b=minhit(wit(P,w,False))
        # two-sided single set: union must hit both
        mm=min(f,b)
        if mm>worst[0]: worst=(mm,P,f,b)
    return cnt,worst
for m in range(4,int(sys.argv[1])+1):
    print(m,run(m),flush=True)
