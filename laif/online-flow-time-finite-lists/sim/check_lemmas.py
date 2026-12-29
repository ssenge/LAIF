"""Checks the cut lemma, volume inequality, group claim and final counts of the README at odd (non-event) times,
and the 2-competitiveness of operation-SRPT on nondecreasing gaps. All data even integers => no event at odd t."""
import random,sys,time
from simulate_policy import ruleB,srpt
def lem(jobs,m,st):
    A=ruleB(jobs);O=srpt(jobs)
    run=[a[3][a[0][-1]] if a[0] else 0 for a in A]; who=[a[0][-1] if a[0] else None for a in A]
    for tau in range(1,len(A),2):
        P,Q,x,key=A[tau]
        if not P: continue
        b=tau
        while b>0 and run[b-1]>0: b-=1
        off=O[tau]; o=len(off); assert o>=1
        h={j:min(key[j],max(run[Q[j]:tau])) for j in Q}
        lab={i:max(run[jobs[i][0]:tau]) for i in off}
        w={i:(m-1 if i in Q else m) for i in off}
        for i in off: assert x[i]<=w[i]*lab[i]
        U=[j for j in Q if j not in off]
        def cut(hi):
            s=b
            for t in range(b,tau):
                if hi(run[t]): s=t+1
            X=[j for j in Q if not hi(h[j]) and jobs[j][0]<s]
            W=sum(1 for t in range(s,tau) if jobs[who[t]][0]<s)
            I=[j for j in x if s<=jobs[j][0]<tau]
            assert sum(jobs[j][2]-x[j] for j in I if j not in off)<=W+sum(x[j] for j in I if j in off)
            return s,X,W
        gs=[0]+sorted(set(lab.values()))+[10**9]; Rt=set()
        for g,g2 in zip(gs,gs[1:]):
            G=[j for j in U if g<=h[j]<g2]
            if not G: continue
            k=max(h[j] for j in G); V=sum(w[i]*lab[i] for i in off if lab[i]<=g)
            s1,X1,W1=cut(lambda c:c>=k); assert W1==0 and len(X1)<=1
            s2,X2,W2=cut(lambda c:c>k)
            low=[j for j in X2 if x[j]<=0 or True]
            assert len(X2)<=2
            u=-(-W2//k); assert len(X2)+max(u,0)<=m+1,(jobs,tau,X2,W2,k)
            X2=[j for j in X2 if j in U];X1=[j for j in X1 if j in U]
            Hn=[j for j in U if h[j]==k and j not in X2]
            R=X2+Hn[:u] if len(Hn)>=u else [j for j in U if h[j]==k]+X1
            assert len(set(R))<=m+1
            assert sum(h[j] for j in U if h[j]<=k and j not in R)<=V
            Rt|=set(R); st['R']=max(st['R'],len(set(R))); st['X2']=max(st['X2'],len(X2)); st['u']=max(st['u'],u)
        assert len(U)-len(Rt&set(U))<=sum(w.values())
        assert len(Q)<=(m+1)*(o+1)+m*o
        st['Q/o']=max(st['Q/o'],len(Q)/o)
def opsrpt(jobs):
    act={};t=0;done=0;F=0
    while done<len(jobs):
        for j,(r,l,p) in enumerate(jobs):
            if r==t: act[j]=0
        F+=len(act)
        if act:
            j=min(act,key=lambda j:(min(a for a in jobs[j][1] if a>act[j])-act[j],j)); act[j]+=1
            if act[j]==jobs[j][2]: del act[j];done+=1
        t+=1
    return F/sum(map(len,srpt(jobs)))
random.seed(int(sys.argv[1]));t0=time.time();st=dict(R=0,X2=0,u=0);st['Q/o']=0;c=0;m2=0
while time.time()-t0<50:
    m=random.choice([2,2,2,3]);n=random.randint(3,14);jobs=[];S=random.choice([6,16,40]);r=0;dec=random.random()<.6
    for i in range(n):
        s=max(1,int(S*(.75**i if dec else 2**(-random.random()*5))))
        l=[s]
        for _ in range(m-1): l.append(l[-1]+random.randint(1,random.choice([s,3*s])))
        r+=random.choice([0,s,l[-1],random.randint(0,2*s)])
        jobs.append((2*r,[2*a for a in l],2*random.choice(l+[l[-1]]*2)))
    lem(jobs,m,st);c+=1
    J=[(r,[l[0],l[0]+max(l[0],l[1]-l[0])]) for r,l,p in jobs]; J=[(r,l,random.choice(l)) for r,l in J]
    q=opsrpt(J); assert q<=2; m2=max(m2,q)
print(c,"instances, all lemma assertions hold; extremes",st,"op-SRPT max",round(m2,3))
