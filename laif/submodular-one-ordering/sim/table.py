# usage: table.py cert_1359_1000_3000.json
# Exact integer check of (E') and (T') from the statement of Theorem 3 only. No square roots: a <= 2 sqrt(b) is tested as a <= 0 or a^2 <= 4b.
import json,sys,random
from fractions import Fraction as Q
J=json.load(open(sys.argv[1]));m=[Q(x) for x in J['m']];rho=Q(*J['rho']);N=len(m)
print('N',N,'rho',rho,'max m',float(m[0]),'min m',float(m[-1]),'monotone',all(x>=y for x,y in zip(m,m[1:])),flush=True)
D=3000000;assert D%N==0
a=[x*D for x in m];assert all(x.denominator==1 for x in a);a=[int(x) for x in a]
R=rho*D;assert R.denominator==1;R=int(R)
b=[R-D-x for x in a];assert min(b)>0 and min(a)>0 and N==3000
p=[a[i]+D//N*(i+1) for i in range(N)]
e2=lambda l,r:l<=0 or l*l<=4*r
bad=[j for j in range(N) if not e2(Q(p[j],D)/(1-1/rho)-1-Q(j,N),Q(j,N))];print('E fails',len(bad),bad[:5],flush=True)
fail=0;cs=[0,0];worst=(10,)
for j in range(N):
    n=N-j;e=N*D-R*n
    for i in range(N):
        if e>0 and e*e>=R*b[i]*n*n:
            l=p[i]*n*e*D;r=R*a[j]*N*(e+b[i]*n);ok=l<=r;cs[1]+=1
            if r*1000<l*1001:worst=min(worst,(r/l,i,j,'G1'))
        else:
            X=p[i]*D*D-R*a[j]*(R+b[i]);ok=X<=0 or X*X<=4*R*R*a[j]*a[j]*R*b[i];cs[0]+=1
        fail+=not ok
print('T fails',fail,'of',sum(cs),'cases (const,other)',cs,'tightest in second case',worst,flush=True)
# Same reduction without g: minimise max(G1,G2) over T numerically and compare c' with h(q') at random real (q,w), also near 0 and 1.
rng=random.Random(5);rh=float(rho);mf=[float(x) for x in m];M=lambda q:mf[min(int(q*N),N-1)]
def kmin(q,B,w):
    G=lambda T:max(w/(1-w)*rh*T/(q*T-B),w*rh*rh*T/(q*T-B)+w*rh*T)
    lo,hi=B/q*(1+1e-12)+1e-12,B/q+(10+1/(1-w))/q   # max of a decreasing and a convex function: unimodal
    for _ in range(200):
        x,y=lo+(hi-lo)*.382,lo+(hi-lo)*.618
        if G(x)<=G(y):hi=y
        else:lo=x
    return G((lo+hi)/2)
top=0
for _ in range(400000):
    f=lambda:rng.choice([rng.random(),10**rng.uniform(-9,0),1-10**rng.uniform(-9,-.01),(rng.randrange(1,N)+rng.choice([0,1e-9,-1e-9]))/N])
    q,w=min(max(f(),1e-12),1),min(max(f(),1e-12),1-1e-12)
    c=1+M(q)/q*rng.choice([1,1,rng.random()]);B=rh-1-q*(c-1)
    t=(1+c/kmin(q,B,w))/(1+M(w)/w)
    if t>top:top=t;print('max c\'/h(q\')',t,'at q,w,c',q,w,c,flush=True)
