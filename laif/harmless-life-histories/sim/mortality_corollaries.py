import numpy as np
from math import exp
from mortality_local import rhoM
rng=np.random.default_rng(5);n=[0,0]
# pair and chain formulas against rho(M); each species with random ordered events; b*=1, q=s
for _ in range(4000):
    s=rng.uniform(.3,4,3);u=lambda:rng.uniform(.1,1.2)
    L1=[('d',1,u()),('c',3,u()),('d',1,u()),('c',3,u())]
    L2=[('d',2,u()),('c',1,u()),('c',4,u()),('d',2,u()),('c',4,u()),('c',1,u()),('d',2,u())]
    L2=[L2[i] for i in rng.permutation(7)];L3=[('c',2,u())]
    f=np.zeros((3,6));f[1,3]=u();f[2,4]=u()
    def frac(L,k):                                  # P(random kill happens before random act k)
        acc=0;num=0;g=0;D=sum(x for t,_,x in L if t=='d')
        for t,kk,x in L:
            if t=='d':acc+=x
            elif kk==k:num+=x*acc;g+=x
        return num/(g*D),g,D
    p1,gs,D1=frac(L1,3);p3,gb,D2=frac(L2,1);p2,gc,_=frac(L2,4);gp=L3[0][2]
    x1=D1*gb*f[1,3]*gs/(s[0]*s[1]);x2=D2*gp*f[2,4]*gc/(s[1]*s[2])
    ok=s[1]*p2*x2<1
    if ok: r=x2/(1-s[1]*p2*x2);ok=x1*(1+s[0]*p1)*(1+s[1]*p3*r)+r<=1
    R=rhoM([L1,L2,L3],f,s);assert ok==(R<=1);n[int(ok)]+=1
    f2=np.zeros((2,4));f2[1,3]=f[1,3];L2p=[('c',1,gb)]
    assert (x1*(1+p1*s[0])<=1)==(rhoM([L1,L2p],f2,s[:2])<=1)
print("chain/pair formulas ok",n)
# culling example: pair r1=6, B=2, D=Delta=1, r2=2.7, hazard H=1.783
def psi(r2,k):
    lo,hi=0,6
    for _ in range(80):
        m=(lo+hi)/2;lo,hi=(m,hi) if k*(r2+2*(6-m)*exp(-m))>m else (lo,m)
    return lo,k*2*exp(-lo)*(7-lo)
H=1.783;print("no cull",psi(2.7,1),"old predators",psi(2.7-H,1),"young predators",psi(2.7-H,exp(-H)))
assert psi(2.7,1)[1]<1<psi(2.7-H,1)[1] and psi(2.7-H,exp(-H))[1]<1
