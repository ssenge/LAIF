"""Tests Lemmas 1 to 3, the block bounds and the cut counts of Theorems 2 and 3 on random trees and orders (exact integers; weights are doubled: 0,1,2)."""
import random, time
from math import ceil
def opt(n,E):
    ad=[set() for _ in range(n)]
    for a,b in E: ad[a].add(b); ad[b].add(a)
    q=[v for v in range(n) if len(ad[v])==1]; k=0
    while q:
        v=q.pop()
        if len(ad[v])!=1: continue
        p=next(iter(ad[v])); k+=1
        for w in list(ad[p]):
            ad[w].discard(p)
            if len(ad[w])==1: q.append(w)
        ad[p].clear()
    return k
def run(n,E,L,rng):
    """L: None = phase rule of Theorem 3, else constant even block bound. Asserts the claims; returns [(k, cuts, |C_t|)]."""
    lim=(lambda j:L) if L else (lambda j:max(2,2*ceil(2**((j-1)/3)/2-1e-12)))
    m=len(E); u,v=E[0]
    r=next((x for a,b in E[1:] for x in (a,b) if x in (u,v)), u)
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    par={r:None}; st=[r]
    while st:
        x=st.pop()
        for w in adj[x]:
            if w not in par: par[w]=x; st.append(w)
    INF=m+1; ct=[[] for _ in range(n)]
    for t,(a,b) in enumerate(E,1):
        ct[a if par[b]==a else b].append(t)
    f=lambda x,i: ct[x][i] if len(ct[x])>i else INF
    y=[0]*n; z=[0]*n; nc=[0]*n; blk=list(range(n)); mem={x:[x] for x in range(n)}; side=[0]*n
    birth={}; cutn=0; ks=[]; hist=[]
    for t,(a,b) in enumerate(E,1):
        p,c=(a,b) if par[b]==a else (b,a)
        nc[p]+=1; k=opt(n,E[:t]); ks.append(k)
        if nc[p]>=2: y[p]=z[p]=2
        elif y[c]==2: pass
        elif y[c]==0 and f(p,1)<f(c,0): y[p]=z[p]=2
        else:
            assert y[p]<=1 and y[c]<=1
            y[p]=y[c]=1
            A,B=mem[blk[p]],mem[blk[c]]; assert A is not B
            b1,b2=birth.get(blk[p]),birth.get(blk[c]); j=k.bit_length()
            i=max(b1,b2) if b1 and b2 else j; assert i<=j
            if len(A)+len(B)>lim(i): z[p]=2; cutn+=1
            else:
                z[p]=max(z[p],1); z[c]=max(z[c],1); fl=1-(side[p]^side[c])
                for x in B: side[x]^=fl
                A.extend(B); birth[blk[p]]=min(b1 or j,b2 or j)
                for x in B: blk[x]=blk[p]
        hist.append((k,y[:],z[:],cutn))
    # final blocks: signs
    ids=sorted(set(blk)); out=[]
    sg={i:rng.randint(0,1) for i in ids}; prev=set()
    for t,(k,yy,zz,cu) in enumerate(hist,1):
        assert sum(yy)<=3*k                                   # Lemma 1
        assert sum(zz)<=sum(yy)+cu                            # bound on Z_t
        C={x for x in range(n) if zz[x]==2 or (zz[x]==1 and side[x]==sg[blk[x]])}
        assert prev<=C; prev=C
        assert all(a in C or b in C for a,b in E[:t])
        d={}
        for x in range(n):
            if zz[x]==1: d[blk[x]]=d.get(blk[x],0)+(1 if side[x]==sg[blk[x]] else -1)
        assert 2*len(C)==sum(zz)+sum(d.values())
        # Lemma 3 for ALL signs at once: worst case |C| = (sum z + sum |d|)/2 <= 2k-1 (k>=1 and t>=2 or m=1)
        assert sum(zz)+sum(map(abs,d.values()))<=2*(2*k-1) ,(E,t)
        assert all(abs(x)<=lim(k.bit_length())//2 for x in d.values())
        out.append((k,cu,len(C)))
    return out
if __name__=="__main__":
    rng=random.Random(5); T=time.time(); it=0
    while time.time()-T<40:
        n=rng.choice([3,4,5,6,8,10,14,20,40]); pth=rng.random()
        E=[(i-1 if rng.random()<pth else rng.randrange(i),i) for i in range(1,n)]
        if rng.random()<.5: rng.shuffle(E)
        else: # time-ordered along depth with noise
            key={e:e[1]+rng.random()*rng.choice([1,5,20]) for e in E}; E.sort(key=key.get)
        l=rng.choice([None,2,4,6,8])
        if it%50==0: # long half paths
            a=rng.randint(60,130); E=[(i-1,i) for i in range(1,a)]+[(rng.randrange(a),i) for i in range(a,160)]; n=160; l=rng.choice([None,8])
            if rng.random()<.7: rng.shuffle(E)
        for k,cu,s in run(n,E,l,rng): assert cu<=50*k**.75 if l is None else cu*(l+1)<=4*k
        it+=1
    print("all claims held on",it,"instances")
