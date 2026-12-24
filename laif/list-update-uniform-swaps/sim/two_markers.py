"""Rule with two markers and one bit per item, ratio 3.2297. A state is the raw order of the six objects of a pair, with every order of objects at the same place.
Checks that cost and successor depend only on the pair state, checks the 98 inequalities with fractions, then plays the rule on real lists."""
import ast,json,os,random
from fractions import Fraction as F
# (item to, new m2, new bit, weight) ; None = stays
ACT={0:[(None,1,1,F(1602,10000)),(1,1,0,F(7506,10000)),(2,1,1,F(892,10000))],1:[(1,'F',0,F(779,10000)),(1,1,0,F(7753,10000)),(2,'F',0,F(1468,10000))]}
R=F(32297,10000)
PHI={ast.literal_eval(k):F(v) for k,v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'two_markers.json'))).items()}
def move(L,z,a,flip=0):
    """tokens (item,i), i=0 item, 1, 2 markers. flip = order used among objects put at one and the same place"""
    to,m2,_,_=a; at={0:[],1:[],2:[],'F':[(z,1)]}
    at['F' if m2=='F' else m2].append((z,2)); at[0 if to is None else to].append((z,0))
    o=lambda s:s[::-1] if flip else s
    out=list(o(at['F']))
    for t in L: out+= o(at[t[1]]) if t[0]==z else [t]
    return tuple(out)
def upd(d,z,x):            # d=W(y first)-W(x first); returns new d, growth of the min
    w=[max(-d,0),max(d,0)]; k=1 if z==x else 0   # w[0]=W(x first), w[1]=W(y first)
    w[k]+=1; w[1-k]=min(w[1-k],w[k]+1); w[k]=min(w[k],w[1-k]+1); return w[1]-w[0],min(w)
def key(L,d,B,x,y):
    P=[t for t in L if t[0] in(x,y)]
    if P[0][0]!=x: x,y,d=y,x,-d
    bl=[]
    for v,i in P:
        if bl and bl[-1][0]==(v==y): bl[-1][1].append(i)
        else: bl.append([v==y,[i]])
    return (tuple((int(o),tuple(sorted(s))) for o,s in bl),d,(B[x],B[y]))
pos=lambda L,x:L.index((x,0))
def pairs():
    import itertools
    seen=set(); todo=[]; table={}; classes={}
    for e in itertools.product(*[list(itertools.permutations([(x,i) for i in range(3)])) for x in(0,1)]): todo.append((e[0]+e[1],1,(1,1)))   # all tie orders at the start
    seen.update(todo); worst=F(-9)
    while todo:
        s=todo.pop(); L,d,B=s; k=key(L,d,B,0,1); lead=[t[0] for t in L][0]
        for z in(0,1):
            rows=[]
            for a in ACT[B[z]]:
                d2,inc=upd(d,z,0); B2=list(B); B2[z]=a[2]; B2=tuple(B2); res=set()
                for fl in(0,1):
                    N=move(L,z,a,fl); c=int(pos(L,1-z)<pos(L,z))+int((pos(L,0)<pos(L,1))!=(pos(N,0)<pos(N,1)))
                    res.add((c,key(N,d2,B2,0,1))); t=(N,d2,B2)
                    if t not in seen: seen.add(t); todo.append(t)
                assert len(res)==1; rows.append((a[3],)+res.pop())
            r=(inc,tuple(rows)); kk=(k,z==lead); assert table.setdefault(kk,r)==r     # quotient is well defined
    ks={k for k,_ in table}; ineq=[]
    for (k,z),(inc,rows) in table.items(): ineq.append(sum(w*(c+PHI[t]) for w,c,t in rows)-PHI[k]-R*inc)
    print('raw states',len(seen),'pair states',len(ks),'inequalities',len(ineq),'max',max(ineq),'tight',sum(v==0 for v in ineq),'extra keys in json',len(set(PHI)-ks),'min phi',min(PHI[k] for k in ks))
    for z in(0,1): assert sum(a[3] for a in ACT[z])==1
    assert max(ineq)<=0 and min(PHI.values())>=0
    print('phi(start) per pair',float(PHI[key(tuple((x,i) for x in(0,1) for i in(1,2,0)),1,(1,1),0,1)])); assert len(ks)==49 and len(ineq)==98 and PHI[key(tuple((x,i) for x in(0,1) for i in(1,2,0)),1,(1,1),0,1)]==0
fPHI={k:float(v) for k,v in PHI.items()}
def play(n,seq,T,rng):
    L=tuple((x,i) for x in range(n) for i in(1,2,0)); B=[1]*n; D={(x,y):1 for x in range(n) for y in range(x+1,n)}; cost=opt=0; ph=sum(fPHI[key(L,D[q],B,*q)] for q in D); assert ph==0; w=-9
    for t in range(T):
        it=[v for v,i in L if i==0]; z=seq(t,it); inc=0; D2=dict(D)
        for q in D:
            if z in q: D2[q],i=upd(D[q],z,q[0]); inc+=i
        cand=[]
        for a in ACT[B[z]]:
            N=move(L,z,a,rng.randrange(2)); B2=B[:]; B2[z]=a[2]; c=it.index(z)+sum(1 for y in it[:it.index(z)] if pos(N,y)>pos(N,z))
            cand.append((c+sum(fPHI[key(N,D2[q],B2,*q)] for q in D),c,N,B2))
        v,c,L,B=min(cand,key=lambda r:r[0]); P=v-c; w=max(w,c+P-ph-float(R)*inc); ph=P; D=D2; cost+=c; opt+=inc; assert cost<=float(R)*opt+1e-9
    return cost/opt,w
if __name__=='__main__':
    pairs(); rng=random.Random(3); W=-9
    for n in(3,4,5,6,8,12):
        T=40*n if n<12 else 150; b=[rng.randrange(n) for _ in range(2*n)]
        for nm,s in dict(last=lambda t,i:i[-1],twice=lambda t,i:(t//2)%n,random=lambda t,i:rng.randrange(n),mix=lambda t,i:i[-1] if rng.random()<.7 else rng.choice(i),period=lambda t,i:b[t%len(b)]).items():
            r,w=play(n,s,T,rng); W=max(W,w); print(n,nm,round(r,4),end='; ')
        print()
    print('largest per-step excess',W)
