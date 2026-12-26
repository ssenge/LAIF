"""Independent check of a dumped strategy table (own successor generation, own feasibility, exact integers).
python verify.py file P Q S w1 w2 .. ; then random real-valued play."""
import sys,itertools,random,time
from fractions import Fraction as Fr
f,P,Q,S=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]);w=list(map(int,sys.argv[5].split(',')));part,parts=int(sys.argv[6]),int(sys.argv[7]);K=len(w);g=P//Q
raw=open(f,'rb').read();R=5+3*K+32;tab={}
for i in range(0,len(raw),R):
    tab[raw[i:i+5+3*K]]=raw[i+5+3*K:i+R]
def settle(a,b):
    # guaranteed final max (units 1/Q) for bin codes a,b ; load in [v-1,v) or exactly 0 if v=0
    best=10**9
    for X,Y in((a,b),(b,a)):
        lx,ly=max(X-1,0),max(Y-1,0)
        best=min(best,max(Q*X,2*P-Q*lx))
        C=-((-(4*P-Q*ly))//3)
        best=min(best,max(C,Q*Y+P,Q*X))
    return best
def canon(p):
    p=[(a,b,q) if a>=b else (b,a,q) for a,b,q in p]
    out=list(p)
    for wt in set(w):
        I=[i for i in range(K) if w[i]==wt]
        for i,z in zip(I,sorted((p[i] for i in I),key=lambda t:(-t[0],-t[1],t[2]))): out[i]=z
    r={}
    return tuple((a,b,r.setdefault(q,len(r))) for a,b,q in out)
def off_add(sums,T,x):
    # sums: all k = floor-volume of one offline bin, both bins <= g
    T2=T+x; s={k for k in sums}|{k+x for k in sums}
    return frozenset(k for k in s if k<=g and T2-k<=g),T2
def enc(o,p):
    m=sum(1<<k for k in o[0]); return m.to_bytes(4,'little')+bytes([o[1]])+bytes(v for t in p for v in t)
def main():
    t0=time.time();root=((frozenset([0]),0),tuple((0,0,0) for _ in w));assert enc(*root) in tab;keys=sorted(tab)[part::parts];st=[(( frozenset(j for j in range(32) if int.from_bytes(k[:4],'little')>>j&1),k[4]),tuple(tuple(k[5+3*i:8+3*i]) for i in range(K))) for k in keys];seen=set();okc=set();ch=0
    cache={}
    while st:
        o,p=st.pop()
        k=enc(o,p)
        if k in seen: continue
        seen.add(k); assert sum(wi*max(P,Q*max(a,b)) for wi,(a,b,_) in zip(w,p))<=S
        vs=tab[k]
        for x in range(g+1):
            if (o,x) not in cache: cache[o,x]=off_add(o[0],o[1],x)
            o2=cache[o,x]
            if not o2[0]: continue
            v=vs[x]; assert v<2**K
            # distinct real loads receiving the item: keyed by (history group, bin); empty bins get no carry
            tg=[(p[i][2],v>>i&1) for i in range(K)]
            free=sorted({t for i,t in enumerate(tg) if p[i][t[1]]>0})
            for bits in itertools.product((0,1),repeat=len(free)):
                c=dict(zip(free,bits)); n=[]
                for i in range(K):
                    ab=[p[i][0],p[i][1]];j=tg[i][1]
                    ab[j]=ab[j]+x+c[tg[i]] if ab[j] else x+1
                    n.append((ab[0],ab[1],tg[i]))
                lo=max(max(a-1,0)+max(b-1,0) for a,b,_ in n);hi=min(a+b for a,b,_ in n)
                if lo>=hi or lo*Q>2*P: continue
                q=canon(n); ch+=1
                if x==0 and q==p: continue
                if (o2,q) in okc: continue
                assert sum(wi*settle(a,b) for wi,(a,b,_) in zip(w,q))<=S or enc(o2,q) in tab
                okc.add((o2,q))
        if len(seen)%50000==0: print(len(seen),round(time.time()-t0),flush=True)
    print('VERIFIED part',part,'/',parts,'states',len(seen),'transitions',ch,'of table',len(tab),'ratio',Fr(S,sum(w)*P),float(Fr(S,sum(w)*P)),round(time.time()-t0,1),'s')
if __name__=='__main__': main()
