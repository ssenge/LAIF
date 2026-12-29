"""Exact (integer event) simulation of rule B; checks every lemma of the README at every slot midpoint."""
import random,sys,time
def srpt(jobs):
    # returns list of active sets per unit slot
    rem={};out=[];t=0;n=len(jobs);done=0
    while done<n:
        for j,(r,l,p) in enumerate(jobs):
            if r==t: rem[j]=p
        out.append(set(rem))
        if rem:
            j=min(rem,key=lambda j:(rem[j],j)); rem[j]-=1
            if rem[j]==0: del rem[j]; done+=1
        t+=1
    return out
def ruleB(jobs):
    P=[];Q={};x={};key={};nxt={};ent={};t=0;done=0;log=[];n=len(jobs)
    ended=None
    while done<n:
        if P and x[P[-1]]==nxt[P[-1]]:
            j=P[-1]
            if x[j]==jobs[j][2]: P.pop();done+=1
            else:
                l=jobs[j][1]; i=l.index(x[j]); d=l[i+1]-l[i]; nxt[j]=l[i+1]
                if d>key[j]: P.pop();key[j]=d;Q[j]=t
        for j,(r,l,p) in enumerate(jobs):
            if r==t: x[j]=0;key[j]=l[0];nxt[j]=l[0];Q[j]=t
        if Q and len(P)<=2*len(Q)-2:
            q=min(Q,key=lambda j:(key[j],j))
            if not P or key[q]<key[P[-1]]: del Q[q];P.append(q)
        assert len(P)<=2*len(Q)+1
        assert all(key[P[i]]>key[P[i+1]] for i in range(len(P)-1))
        if P:
            y=P[-1]; assert sum(key[i]<key[y] for i in Q)<=1
        if done<n: log.append((list(P),dict(Q),dict(x),dict(key)))
        if P: x[P[-1]]+=1
        t+=1
    return log
def check(jobs,m):
    A=ruleB(jobs);O=srpt(jobs)
    flow=sum(len(a[0])+len(a[1]) for a in A);opt=sum(map(len,O));worst=0
    run=[a[3][a[0][-1]] if a[0] else 0 for a in A]
    for t,(P,Q,x,key) in enumerate(A):
        # observation at start-of-slot t + eps (service eps ignored: use t with slot t's key counted as running)
        n=len(P)+len(Q); o=len(O[t]) if t<len(O) else 0
        if n==0: continue
        assert o>=1
        assert len(Q)<=(m+1)*(o+1)+m*o,(jobs,t)
        assert n<=3*len(Q)+1
        worst=max(worst,n/o)
    return flow/opt,worst
if __name__=="__main__":
    random.seed(int(sys.argv[1]));t0=time.time();best=0;bw=0;c=0
    while time.time()-t0<45:
        m=random.choice([2,2,2,3]);n=random.randint(2,14);S=random.choice([4,10,40]);H=random.choice([0,10,60])
        jobs=[]
        for _ in range(n):
            s=max(1,int(S*2**(-random.random()*5)));l=sorted({random.randint(1,2*s) for _ in range(m)} if random.random()<.5 else {s,s+random.randint(1,s)})
            jobs.append((random.randint(0,H),l,random.choice(l)))
        r,w=check(jobs,m);best=max(best,r);bw=max(bw,w);c+=1
    print(c,"instances ok; max flow ratio",round(best,3),"max pointwise",bw)
