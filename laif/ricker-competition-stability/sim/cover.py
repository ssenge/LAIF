# share of the stable region r in [2,R], 1<s<2 covered; T4: conditions of Theorem 4, T5: criterion of Theorem 5.  usage: cover.py R
import numpy as np,sys,time
from criterion import crit
lam2=lambda p,q,c:q-((p+q)-np.sqrt((p-q)**2+4*c*p*q))/2
g=np.random.default_rng(7);t0=time.time();N=0;C=dict(a=0,z=0,T4=0,T5=0,un=0);F=[]
while time.time()-t0<22:
    r=g.uniform(2,float(sys.argv[1]));s=g.uniform(1,2);rho=g.uniform(0,2);a=(r-rho)/s;c=g.uniform(0,min(1,a*s/r));b=c/a
    if s<=b*r:continue
    p=rho/(1-c);q=(s-b*r)/(1-c)
    if not(p<2 and q<2 and c*p*q<(2-p)*(2-q)):continue
    al=lam2(p,q,c);lam=q-al;be=a*q;tm=np.exp(s-1)/q;h=lambda t:np.log(t)-lam*(t-1)
    C1=lam<=1 and (lam*tm<=1 or be*h(tm)>=al*h(1/lam));C2=al*(1-al/be)<=1
    C["s"]=C.get("s",0)+(C1 and al<=1);N+=1;C['a']+=C2;C['z']+=C1;T=C1 and C2;C['T4']+=T;t3=crit(r,s,a,b)>0;C['T5']+=t3;C['un']+=T or t3
    if not(T or t3):F.append((p,q,c,b,s,al,lam))
print('rmax',sys.argv[1],'n',N,{k:round(float(v/N),3) for k,v in C.items()})
F=np.array(F);print('uncovered by both',len(F),'share with lam>1: %.2f, al(1-th)>1: %.2f, only y-bound: %.2f'%((F[:,6]>1).mean(),(F[:,5]*(1-F[:,5]*F[:,3]/F[:,1]/F[:,2])>1).mean(),((F[:,6]<=1)&(F[:,5]*(1-F[:,5]*F[:,3]/F[:,1]/F[:,2])<=1)).mean()))
