"""Three-state cycle, k+ = 3, k- = 1 (Theorem 5(b)); numerical illustration, not part of the proof. Needs numpy and mpmath, about 5 seconds.
The law of (min J, max J) comes from exact integer counts of walks staying in a box, with Poisson weights to 150 digits.
Prints the levels m <= 32 at which the end values of the U_ext optimiser violate E[(M - l); L <= l] <= 0, l = 3^-m (in the code: k),
and a lower bound for the gap from the cheapest repair of one violated level."""
import numpy as np
from mpmath import mp,mpf,exp,log,nstr
mp.dps=150; KP,KM=3,1; q=mpf(KP)/KM; S=KP+KM
A,B,Nn=45,55,170                       # min J >= -A+1.., max J <= B-1 resolved; Nn jumps
D=10**150
Ts=[mpf(1)/4,mpf(1)/2,mpf(1),mpf(2)]
W=[]                                    # integer weights e^{-sT}(T)^n/n! * 10^150 ; counts carry KP^up KM^down
for T in Ts:
    w=exp(-S*T); r=[]
    for n in range(Nn+1): r.append(int(w*D)); w*=T/(n+1)
    W.append(r)
box=[[[0]*(B+1) for _ in range(A+1)] for _ in Ts]   # P(min>-a,max<b)
for a in range(1,A+1):
    for b in range(1,B+1):
        v=np.array([0]*(a+b+1),dtype=object); v[a]=1   # index i=J+a, absorbing 0 and a+b
        acc=[W[t][0] for t in range(4)]
        for n in range(1,Nn+1):
            u=np.array([0]*(a+b+1),dtype=object)
            u[1:-1]=KP*v[:-2]+KM*v[2:]; u[0]=u[-1]=0; v=u; s=int(v.sum())
            for t in range(4): acc[t]+=W[t][n]*s
        for t in range(4): box[t][a][b]=acc[t]
for t,T in enumerate(Ts):
    P=lambda a,b:mpf(box[t][a][b])/D
    p={(m,x):P(m+1,x+1)-P(m,x+1)-P(m+1,x)+P(m,x) for m in range(A) for x in range(B)}   # min=-m,max=x
    EH=sum(q**m*v for (m,x),v in p.items()); EL=sum(q**-x*v for (m,x),v in p.items())
    rho=lambda m,x:(m+x)*log(q)/(q**m-q**-x)
    c=sorted((k for k in p if k!=(0,0)),key=lambda k:-rho(*k)); K=EH-1; r={(0,0):mpf(0)}; lam=None; U=-sum(m*log(q)*v for (m,x),v in p.items())
    for (m,x) in c:
        d=(q**m-q**-x)*p[m,x]; f=min(mpf(1),K/d) if K>0 else mpf(0); r[m,x]=f; K-=f*d; U+=f*(m+x)*log(q)*p[m,x]
        if f<1 and lam is None: lam=((m,x),rho(m,x),f)
    val=[]; best=(0,None)
    for k in range(1,33):
        l=q**-k; e=sum((q**m-r[m,x]*(q**m-q**-x)-l)*v for (m,x),v in p.items() if x>=k)
        val.append(e/(l*sum(v for (m,x),v in p.items() if x>=k)))
        if e>0:                         # cheapest way to restore the inequality: raise r where L<=l, pay (lam-rho) per unit of mean
            need=e; cost=mpf(0)
            for (m,x) in c:
                if x>=k and r[m,x]<1 and need>0:
                    y=min(need,(1-r[m,x])*(q**m-q**-x)*p[m,x]); need-=y; cost+=y*(lam[1]-rho(m,x))
            if cost>best[0]: best=(cost,k)
    pos=[k+1 for k,e in enumerate(val) if e>0]
    # proof inequality with j,c: first k at which the printed estimate is contradicted, lam of this T
    est=None
    for k in range(2,2000):
        j=next(j for j in range(1,60) if (k+j)*log(q)/(q**j-q**-k)<lam[1])
        if k*log(q)+log(q**j-q**-k)-S*T+j*log(KP*KM*T*T)>sum(log(mpf(i)) for i in range(k+1,k+2*j+1)): est=(k,j);break
    print('T=%s mass-1 %s U_ext %s EL %s | threshold class (m,x)=%s lam=%s frac=%s'%(nstr(T,3),nstr(sum(p.values())-1,2),nstr(U,8),nstr(EL,4),lam[0],nstr(lam[1],6),nstr(lam[2],4)))
    print('  violated levels',pos,'| E[(N-l);L<=l]/(l P(L<=l)) near first:',{k:nstr(val[k-1],3) for k in range(max(1,pos[0]-2),pos[0]+3)},'| gap >=',nstr(best[0],3),'from level',best[1],'| hand estimate contradicts from (k,j)=',est)
