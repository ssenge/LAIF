# sim_timer.py d n steps seed : plays the deterministic timer rule on a real list with integer d, exact rationals; asserts the summed step inequality of LARGE_D.md at every request
import sys,json,random,os
from fractions import Fraction as F
d,n,steps,seed=map(int,sys.argv[1:5]);random.seed(seed);C=[json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'timer_%s.json'%s))) for s in ('0','13')];N,A,D=C[0]['N'],C[0]['A'],C[0]['D']
ev={int(a):p for a,p in C[0]['P'].items()};T=max(ev);th=F(13,d) if d%8 else F(0);assert d>=13
R=(1-th)*F(*C[0]['R'])+th*F(*C[1]['R'])
nodes=[]
for j in range(T+1):
    nodes.append((j,j>A))
    if j==A or (j in ev and j<T):nodes.append((j,True))
last={j:max(k for k,x in enumerate(nodes) if x[0]==j) for j in range(T+1)}
# denominators: positions are multiples of 1/d ; phi value returned = d*Phi (requests units)
memo={}
def phi(o,e,c0,c1): # o order of objects 0..3 of the pair, e integer, ages c in units 1/(dN)
    k=(o,e,c0,c1)
    if k in memo:return memo[k]
    p=[]
    for v in (e*N,):p.append((v//d,v%d))
    j0,f0=divmod(c0,d);j1,f1=divmod(c1,d);p.append((last[j0],f0));k1=last[j1]
    p.append((k1+1,d-f1) if f1 else (k1,0)) # third axis is decreasing: base = upper node
    base=[x[0] for x in p];fr=[x[1] for x in p]
    def V(q):
        oo,u,a,b=o,*q
        if oo[0]>=2:oo,u,a,b=tuple(v^2 for v in oo),-u,b,a
        s='%s|%d|%d|%d'%(''.join(map(str,oo)),u,a,b);return (1-th)*C[0]['phi'][s]+th*C[1]['phi'][s]
    ax=sorted(range(3),key=lambda i:-fr[i]);w=[d]+[fr[i] for i in ax]+[0];s=0;q=base[:]
    for i in range(4):
        if w[i]>w[i+1]:s+=(w[i]-w[i+1])*V(q)
        if i<3:q[ax[i]]+=(1,1,-1)[ax[i]]
    memo[k]=s/D*F(1,N);return memo[k]   # (1/d weights)*(V/D in units swap=N) * d/N
L=[(x,0) for x in range(n)];E={(x,y):(d if x<y else -d) for x in range(n) for y in range(n) if x!=y};age=[0]*n # E[x,y]=W(y first)-W(x first)
def order(L,x,y):return tuple(2*(z==y)+m for z,m in L if z in(x,y))
def pair(L,age,x,y):return phi(order(L,x,y),E[x,y],age[x],age[y])
cost=opt=0;worst=None;Phi0=sum(pair(L,age,x,y) for x in range(n) for y in range(x));mode=0;hot=[0]
for t in range(steps):
    if t%(3*d)==0:mode=random.randrange(4);hot=random.sample(range(n),random.randint(1,min(3,n)))
    items=[z for z,m in L if m==0]
    x=items[-1] if mode==0 else random.choice(hot) if mode==1 else random.choice(items) if mode==2 else (hot[0] if random.random()<.7 else items[-1])
    pos=items.index(x);oth=[y for y in range(n) if y!=x];old=sum(pair(L,age,x,y) for y in oth);inc=0
    for y in oth:
        if E[x,y]<0:inc+=1
        e=min(E[x,y]+1,d);E[x,y]=e;E[y,x]=-e
    c=age[x];c2=c+N;j=c2//d;t0=j*d;hit=j if c<t0<=c2 and (j==A or j in ev) else None
    rest=[o for o in L if o!=(x,1)];front=[(x,1)]+rest;opts=[]
    if hit is None:opts=[(L,c2)]
    elif hit==A:opts=[(front,c2)]
    else:
        for nm in ev[hit]:
            if nm=='s':opts.append((L,c2))
            if nm=='h':opts.append((front,c2))
            if nm=='g':opts.append(([(x,0) if o==(x,1) else o for o in L if o!=(x,0)],c2-t0))
            if nm=='q':opts.append(([(x,0)]+[o for o in rest if o!=(x,0)],c2-t0))
    best=None
    for L2,a2 in opts:
        ag=age[:];ag[x]=a2;p2=[z for z,m in L2 if m==0].index(x);assert p2<=pos
        v=d*(pos-p2)+sum(pair(L2,ag,x,y) for y in oth)
        if best is None or v<best[0]:best=(v,L2,ag,p2)
    v,L,age,p2=best;assert pos+v-old<=R*inc,(t,float(pos+v-old),float(R*inc))
    cost+=pos+d*(pos-p2);opt+=inc
P1=sum(pair(L,age,x,y) for x in range(n) for y in range(x));assert cost<=R*opt+Phi0-P1
print('d',d,'n',n,'steps',steps,'ok, R %.4f, cost/OPT2 %.4f'%(R,cost/opt))
