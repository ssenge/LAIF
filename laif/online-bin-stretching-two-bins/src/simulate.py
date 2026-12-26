"""Play the table strategy on random real (float) instances that fit offline; report the worst expected max load."""
import sys,random,time
import verify as V
P,Q,S,w,K,g=V.P,V.Q,V.S,V.w,V.K,V.g;G=P/Q
def play(items):
    """items in units; returns weighted mean of max load / G"""
    L=[[0.,0.] for _ in w];o=(frozenset([0]),0);done=[None]*K;hist=[()]*K;settled=False
    for r in items:
        if not settled:
            code=[];
            for i in range(K):
                a,b=L[i];ca=int(a)+1 if a>0 else 0;cb=int(b)+1 if b>0 else 0
                code.append((ca,cb))
            if sum(wi*V.settle(max(c),min(c)) for wi,c in zip(w,code))<=S:
                settled=True;mode=[]
                for i in range(K):
                    best=None
                    for X in(0,1):
                        x,y=code[i][X],code[i][1-X];lx,ly=max(x-1,0),max(y-1,0)
                        for t,c in(('rest',max(Q*x,2*P-Q*lx)),('fill',max(-((-(4*P-Q*ly))//3),Q*y+P,Q*x))):
                            if best is None or c<best[0]: best=(c,t,X)
                    mode.append(list(best))
        if settled:
            for i in range(K):
                c,t,X=mode[i];C=c/Q
                if t=='fill':
                    if 2*G-C<=L[i][X]<=C: mode[i]=[c,'rest',X];t='rest'
                    elif L[i][X]+r<=C: L[i][X]+=r;continue
                    else: L[i][1-X]+=r;mode[i]=[c,'rest',1-X];continue
                L[i][1-X]+=r
            continue
        x=int(r)
        # table state: a>=b codes, groups by identical history; policies have distinct weights here
        p=[];gid={}
        sw=[]
        for i in range(K):
            f=code[i][0]<code[i][1];sw.append(f);p.append((max(code[i]),min(code[i]),gid.setdefault(hist[i],len(gid))))
        q=V.canon(tuple(p));v=V.tab[V.enc(o,q)][x];o=V.off_add(o[0],o[1],x)
        for i in range(K):
            j=(v>>i&1)^sw[i];L[i][j]+=r;hist[i]+=(j,)
    return sum(wi*max(l) for wi,l in zip(w,L))/sum(w)/G
def cut(rng):
    n=rng.choice([1,2,2,3,3,4,6,12]);k=rng.random()
    if k<.5: c=sorted(rng.random() for _ in range(n-1))
    elif k<.75: c=sorted(rng.choice([1/6,1/4,1/3,5/12,1/2,7/12,2/3,3/4,5/6])for _ in range(n-1))
    else: c=[i/n for i in range(1,n)]
    c=[0]+c+[1];return [(b-a)*G*(1-1e-9) for a,b in zip(c,c[1:]) if b-a>1e-6]
rng=random.Random(1);t=time.time();worst=(0,);n=0
while time.time()-t<30:
    it=cut(rng)+cut(rng);m=rng.random()
    if m<.4: it.sort()
    else: rng.shuffle(it)
    if m>.8: it.sort(key=lambda z:z+rng.random()*G/3)
    r=play(it);n+=1
    if r>worst[0]: worst=(r,[round(z/G,3) for z in it])
print('plays',n,'worst mean',worst,'bound',S/sum(w)/P)
