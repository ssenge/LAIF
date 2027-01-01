"""Exact / numerical checks of the lemmas in proofs/PROOFS.md (asserts)."""
import numpy as np, random
from scipy.linalg import expm
from scipy.special import ive
rng=random.Random(1); worst=[0,0,0]
def graph(n,extra):
    E={(rng.randrange(i),i) for i in range(1,n)}
    for _ in range(extra):
        a,b=sorted(rng.sample(range(n),2)); E.add((a,b))
    return sorted(E)
graphs=[(n,graph(n,x)) for n in (5,7,8) for x in (0,2,6)]+[(9,[(i,i+1) for i in range(8)]),(9,[(0,i) for i in range(1,9)])]
for n,E in graphs:
    I=np.eye(n); A=[]
    for x,y in E:
        q=I[x]-I[y]; A.append(I-np.outer(q,q)/2)
    L=sum(a-I for a in A)                        # generator of the annealed walk
    G=sum(np.kron(a,a)-np.eye(n*n) for a in A)   # generator of E[h h^T]
    dt=.5; S=expm(G*dt); Pd=[expm(L*dt*k) for k in range(41)]
    C=I.copy(); k=0                              # C = E f_s f_s^T, f_0 iid variance 1
    for k in range(1,41):
        C=(S@C.ravel()).reshape(n,n); s=k*dt
        for x,y in E:                            # Lemma 2: gradient <= 2/s
            D=C[x,x]+C[y,y]-2*C[x,y]; worst[0]=max(worst[0],D*s/2)
        Cr=C.copy()
        for j in range(1,41):                    # Lemma 3: increment <= (r+2)/(2s)
            Cr=(S@Cr.ravel()).reshape(n,n); r=j*dt
            inc=np.diag(Cr)+np.diag(C)-2*np.diag(Pd[j]@C)
            worst[1]=max(worst[1],(inc*2*s/(r+2)).max())
print("ratios to the bounds of Lemma 2, 3 (must be <=1):",worst[:2]); assert max(worst)<=1+1e-9
# survival S(s) on Z^2 with killing rate 1/2 at 0: 1 = S + (1/2) p*S
h=.02; N=10000; u=np.arange(N+1)*h; p=ive(0,u)**2; Su=np.ones(N+1)
for i in range(1,N+1):
    conv=h*(p[1:i]@Su[i-1:0:-1]+.5*p[i]*Su[0]); Su[i]=(1-.5*conv)/(1+.25*h*p[0])
G=np.concatenate([[0],np.cumsum((p[1:]+p[:-1])/2)*h])
for s in (10,50,100):
    i=round(s/h); tail=.5*(G[2*i]-G[i]); lo=(1-tail)/(1+.5*G[i]); print("s",s,"S",round(Su[i],4),"lower bound",round(lo,4),"S ln s",round(Su[i]*np.log(s),3)); assert Su[i]>=lo
# race along a path in a b-ary tree: value at the root >= 2^-n, success prob = prod 1/deg
b,nn=3,3; par={};ch={0:[]};lev=[0];c=1
for _ in range(nn):
    new=[]
    for a in lev:
        for _ in range(b): par[c]=a; ch[a].append(c); ch[c]=[]; new.append(c); c+=1
    lev=new
nb={v:ch[v]+([par[v]] if v else []) for v in range(c)}; ed=[(par[v],v) for v in range(1,c)]
w=lev[0]; ok=0; R=40000
for _ in range(R):
    f=[0.]*c; f[w]=1.; cur=w
    while True:
        x,y=rng.choice(ed); f[x]=f[y]=(f[x]+f[y])/2
        if cur in (x,y):
            if {x,y}=={cur,par[cur]}:
                cur=par[cur]
                if cur==0: ok+=1; assert f[0]>=2**-nn; break
            else: break
pred=1.; v=w
while v: pred/=len(nb[v]); v=par[v]
print("race success",ok/R,"predicted",pred); assert abs(ok/R-pred)<5*(pred/R)**.5
