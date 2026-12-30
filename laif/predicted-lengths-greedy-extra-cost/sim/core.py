from fractions import Fraction as F
import numpy as np
def Phi(u):
    s=sorted(u); n=len(s); return sum((n-i)*x for i,x in enumerate(s))
def greedy(y,R):
    """Algorithm 1 (MRC_R) on correct sorted predictions, exact. returns total cost, states at completions"""
    n=len(y); y=[F(v) for v in y]; R=F(R); e=[F(0)]*n; t=F(0); D=F(0); cost=F(0); states=[]
    j=0
    while j<n:
        N=n-j
        if N==1:
            t+=y[j]-e[j]; e[j]=y[j]; cost+=t; states.append((t,e[:])); break
        l=e[j+1]; assert all(e[k]==l for k in range(j+1,n))
        gc=1+sum(e[i]>e[j] for i in range(n) if i!=j)
        gr=1+sum(e[i]>l for i in range(n) if i!=j)+F(N,2)
        a=F(1) if (D<0 or R*gc>=N) else (gr-N/R)/(gr-gc)
        b=(1-a)/(N-1)
        dD=N-R*gc if a==1 else F(0)
        dt=[(y[j]-e[j])/a]
        if dD>0: dt.append(-D/dD)
        for p in y[:j]:
            if p>e[j]: dt.append((p-e[j])/a)
            if b>0 and p>l: dt.append((p-l)/b)
        if b>0: dt.append((y[j+1]-l)/b)
        d=min(dt); assert d>0
        t+=d; e[j]+=a*d
        for k in range(j+1,n): e[k]+=b*d
        D+=dD*d
        while j<n and e[j]==y[j]:
            cost+=t; states.append((t,e[:])); j+=1
        F_=sum(s[0] for s in states)+(n-j)*t
        assert D==F_-R*Phi(e)<=0
    return cost,states
def check_plan(U,y,R):
    """exact feasibility for LP (4); returns cost"""
    n=len(y); prev=[F(0)]*n; S=F(0)
    for i,u in enumerate(U):
        assert all(p<=v<=q for p,v,q in zip(prev,u,y)) and all(u[j]==y[j] for j in range(i+1))
        T=sum(u); assert S+(n-i)*T<=R*Phi(u),(i,float(S+(n-i)*T-R*Phi(u)))
        S+=T; prev=u
    return S
def best(y,R):
    """LP (4) by HiGHS on n*Phi variables (floating point); returns value"""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    n=len(y); y=[float(v) for v in y]; sc=max(y); y=[v/sc for v in y]; R=float(R)
    U=lambda i,j:i*n+j
    r=[];c=[];v=[];rhs=[];nv=n*n;row=0
    bnd=[(y[j],y[j]) if j<=i else (0,y[j]) for i in range(n) for j in range(n)]
    def add(es,b):
        nonlocal row
        for k,x in es: r.append(row);c.append(k);v.append(x)
        rhs.append(b);row+=1
    for i in range(1,n):
        for j in range(i,n): add([(U(i-1,j),1),(U(i,j),-1)],0)
    for i in range(n):
        es={}
        for a in range(i):
            for j in range(n): es[U(a,j)]=1.
        for j in range(n): es[U(i,j)]=n-i-R
        cst=0
        for a in range(n):
            for b in range(a+1,n):
                if b<=i: cst+=min(y[a],y[b])
                else:
                    es[nv]=-R
                    add([(nv,1),(U(i,a),-1)],0); add([(nv,1),(U(i,b),-1)],0)
                    bnd.append((0,None)); nv+=1
        add(list(es.items()),R*cst)
    obj=np.zeros(nv); obj[:n*n]=1
    s=linprog(obj,A_ub=coo_matrix((v,(r,c)),shape=(row,nv)).tocsr(),b_ub=rhs,bounds=bnd,method='highs')
    assert s.status==0,s.message
    return s.fun*sc, s.x[:n*n].reshape(n,n)*sc
def ratio(y,R):
    P=float(Phi([F(v) for v in y])); g=float(greedy(y,R)[0]-Phi([F(v) for v in y])); b=best(y,R)[0]-P
    return g,b,g/b if b>1e-9*P else float('nan')
