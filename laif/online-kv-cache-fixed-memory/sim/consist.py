# end-to-end check of Section 2.3: explicit OPT schedule cost and feasibility, and Lemma 4 + constants of the text
import math
G={6:([((3,1),1),((1,2),1)],[(0,(1,2)),(1,(2,4))],5,(0,5),[(0,(2,2))],2,(1,2)),
   7:([((1,2),1),((4,1),1)],[(0,(2,5))],5,(0,5),[(0,(1,2)),(1,(1,2)),(1,(1,2))],3,(0,3)),
   8:([((1,3),2/3),((5,1),1)],[(0,(2,4))],4,(3,4),[(0,(1,3)),(1,(1,3)),(3,(1,3)),(3,(1,3))],6,(0,6))}
for M in (9,10,14): G[M]=([((4,1),M//5),((1,3),1)],[(0,(M-6,6))],6,(0,6),[(0,(M-5,1))],1,(0,3))
def alone(M,j,k):
    if j==(1,3) and M==8: return [3*(i//2)+i%2 for i in range(k)]
    if j==(4,1): return [i//(M//5) for i in range(k)]
    return list(range(k))
for M,(B,SQ,pQ,rP,SP,pP,rQ) in G.items():
    for n in (3600*4,40000):
        T=int(math.isqrt(n)/M)//3*3;T0=T+M
        if T<M: continue
        for blocked in (0,1):
            S,per,(off,rp)=((SP,pP,rQ),(SQ,pQ,rP))[blocked]
            b,kb=B[blocked][0],round(B[blocked][1]*T);rd,kr=B[1-blocked][0],round(B[1-blocked][1]*T)
            sch=[(0,t,b) for t in alone(M,b,kb)];assert max(t+b[1] for _,t,_ in sch)<=T0
            sch+=[(0,T0+off+rp*i,rd) for i in range(kr)]
            i=0
            while len(sch)<n:
                t=T0+per*(i//len(S))+S[i%len(S)][0];sch.append((t,t,S[i%len(S)][1]));i+=1
            load={}
            for a,t,(s,o) in sch:
                assert t>=a
                for d in range(o): load[t+d]=load.get(t+d,0)+s+d+1
            cost=sum(t+j[1]-a for a,t,j in sch)
            assert max(load.values())<=M and cost<=14*n and kb+kr<=M*T
            print('OK M',M,'n',n,'T',T,'blocked','PQ'[blocked],'peak',max(load.values()),'OPT/n <=',round(cost/n,2))
