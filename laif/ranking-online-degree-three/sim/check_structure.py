"""Tests of the structural lemma on random graphs (independent simulation of Ranking)."""
import random
random.seed(5)
def rk(nb,r,off):           # match rank per arrival, set of used
    used={};out=[]
    for j,N in enumerate(nb):
        c=[(r[x],x) for x in N if x in off and x not in used]
        if c: y,x=min(c); used[x]=j; out.append(y)
        else: out.append(1.0)
    return out,used
def thr(nb,out,x,v): return max([out[j] for j in range(v) if x in nb[j]],default=0.0)
g=[456]*8+[508,530,545,560,578,597,614,634,649,685,704,729,751,772,795,817,845,870,896,923,971,1000]
gf=lambda y:g[int(y*30)]/1000 if y<1 else 1.0
def Gf(y): k=int(y*30); return sum(g[:k])/30000+(y*30-k)*(g[k] if k<30 else 0)/30000
cnt=[0]*4; bad=0; T=0
while T<150000:
    n=random.randint(3,8); nb=[random.sample(range(n),3) for _ in range(random.randint(2,9))]; v=len(nb)-1
    if random.random()<.5: v=random.randrange(len(nb))
    u,w1,w2=random.sample(nb[v],3); r=[random.random() for _ in range(n)]; al=set(range(n)); T+=1
    R,used=rk(nb,r,al-{u}); yc=R[v]; t=thr(nb,R,u,v)
    R0,_=rk(nb,r,al-{u,w1,w2}); a1,a2,t0=(thr(nb,R0,x,v) for x in (w1,w2,u))
    R1,_=rk(nb,r,al-{u,w2}); s2,t2=thr(nb,R1,w2,v),thr(nb,R1,u,v)
    R2,_=rk(nb,r,al-{u,w1}); s1,t1=thr(nb,R2,w1,v),thr(nb,R2,u,v)
    if r[w1]<a1 and s2>a2: bad+=1
    if r[w2]<a2 and s1>a1: bad+=1
    if r[w1]>a1 and r[w2]>a2: pred=(t0,min(r[w1],r[w2]));cnt[0]+=1
    elif r[w1]<a1 and r[w2]>s2: pred=(t2,r[w2]);cnt[1]+=1
    elif r[w2]<a2 and r[w1]>s1: pred=(t1,r[w1]);cnt[2]+=1
    else: pred=(t,1.0);cnt[3]+=1
    if pred!=(t,yc): bad+=1
    # gain bound pointwise in y_u
    if T%5==0:
        y=random.random(); r2=r[:]; r2[u]=y; S,us=rk(nb,r2,al)
        gain=(gf(y) if u in us else 0)+(1-gf(S[v]) if S[v]<1 else 0)
        b=1-gf(yc) if yc<1 else 0
        lo=gf(y)+b if y<t else (1 if y<yc else b)
        if gain<lo-1e-12: bad+=1
print('cases both/w2 only/w1 only/none',cnt,'violations',bad)
