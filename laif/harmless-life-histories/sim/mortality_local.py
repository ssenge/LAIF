# linear worst case: random timings never beat rho(M); parity timing attains it. ages <= 40
import numpy as np
rng=np.random.default_rng(1)
def web(n,rng):
    """events per species: ordered list of ('d',l,size) and ('c',k,size) then breeding; channel k<n: pressure of k, k>=n: food made of species k-n"""
    ev=[];f=np.zeros((n,2*n))
    for j in range(n):
        L=[]
        if j+1<n: L+=[('d',j+1,x) for x in rng.uniform(.1,1,rng.integers(1,3))]+[('c',n+j,x) for x in rng.uniform(.1,1,rng.integers(1,3))]
        if j>0: L+=[('c',j,x) for x in rng.uniform(.1,1,rng.integers(1,3))]; f[j,n+j-1]=rng.uniform(.2,1)
        if rng.random()<.3: L+=[('d',j,.3),('c',j,.3)]            # cannibalism
        rng.shuffle(L:=[tuple(x) for x in L]) if False else None
        L=[L[i] for i in rng.permutation(len(L))]; ev.append(L)
    return ev,f
def inv(ev,f):
    n=len(ev);K=2*n;a=f.copy();g=np.zeros((K,n));Z=np.zeros((K,K))
    for j,L in enumerate(ev):
        acc=np.zeros(K)
        for t,k,x in L:
            if t=='d': acc[k]+=x
            else: g[k,j]+=x; Z[k]+=x*acc
        a[j]+=acc
    return a,g,Z
def rhoM(ev,f,s):
    a,g,Z=inv(ev,f);n=len(ev)
    return max(abs(np.linalg.eigvals(np.block([[np.diag(1/(1+s)),a/(1+s)[:,None]],[g,Z]]))))
def rad(ev,f,s,ages,T):
    """spectral radius of the linearized recursion; b*=1"""
    n=len(ev);K=2*n;A=max(T);C=np.zeros((A+1,n+K,n+K))   # y(t)=sum C[h] y(t-h)
    for j,L in enumerate(ev):
        C[T[j],j,j]+=1
        for k in range(K): C[0,j,n+k]+=f[j,k]
        for (t,k,x),al in zip(L,ages[j]):
            if t=='d': C[T[j]-al,j,n+k]-=x
            else:
                C[al,n+k,j]+=x
                for (t2,l,y),a2 in zip(L,ages[j]):
                    if t2=='d' and a2<al: C[al-a2,n+k,n+l]-=x*y
        C[:,j]/=1+s[j]
    I=np.linalg.inv(np.eye(n+K)-C[0]);C=np.einsum('ij,hjk->hik',I,C)
    N=n+K;B=np.zeros((A*N,A*N));B[:N]=C[1:].transpose(1,0,2).reshape(N,-1);B[N:,:-N]=np.eye((A-1)*N)
    return max(abs(np.linalg.eigvals(B)))
def parity(ev):
    ages=[];T=[]
    for L in ev:
        t=0;r=[]
        for e in L:
            t+=1
            if t%2!=(e[0]=='d'): t+=1
            r.append(t)
        t+=1;t+=t%2;ages.append(r);T.append(t)
    return ages,T
def randages(ev,rng,A):
    ages=[];T=[]
    for L in ev:
        x=np.sort(rng.choice(np.arange(1,A+1),len(L)+1,replace=False));ages.append(list(x[:-1]));T.append(x[-1])
    return ages,T
def scale(ev,f,s,target):
    """scale gains f so that rho(M)=target"""
    lo,hi=0,1e4
    if rhoM(ev,0*f,s)>=target or rhoM(ev,hi*f,s)<target: return None
    for _ in range(60):
        m=(lo+hi)/2;lo,hi=(m,hi) if rhoM(ev,m*f,s)<target else (lo,m)
    return lo*f
if __name__=="__main__":
    import time;t0=time.time();cnt=0;worst=0;best=[];opt=[]
    while cnt<60:
        n=2+cnt%2;ev,f=web(n,rng);s=rng.uniform(.5,3,n)
        fi=scale(ev,f,s,.995);fo=scale(ev,f,s,1.01)
        if fi is None or fo is None: continue
        cnt+=1
        ag,T=parity(ev);assert max(T)<=40
        assert rad(ev,fi,s,ag,T)<1<rad(ev,fo,s,ag,T)
        best.append(rad(ev,fo,s,ag,T)-1)
        A=[12,20,40][cnt%3]
        for _ in range(4 if A==40 else 15): worst=max(worst,rad(ev,fi,s,*randages(ev,rng,A)))
        if cnt<=6:  # hill climb over timings 10% outside, started from random ages
            f2=scale(ev,f,s,1.1)
            if f2 is None: continue
            cur=randages(ev,rng,14);v=rad(ev,f2,s,*cur);v0=v
            for _ in range(250):
                c=[list(x) for x in cur[0]];T=list(cur[1]);j=rng.integers(n);full=c[j]+[T[j]]
                full[rng.integers(len(full))]=int(rng.integers(1,15))
                if any(np.diff(full)<=0):continue
                c[j]=full[:-1];T[j]=full[-1];w=rad(ev,f2,s,c,T)
                if w>=v:cur=(c,T);v=w
            opt.append((round(v0,4),round(v,4),round(rad(ev,f2,s,*parity(ev)),4)))
    assert worst<1
    print("inside .995: worst random radius",worst,"| parity excess at 1.01: min",min(best),"| climb (start,end,parity)",opt,time.time()-t0)
