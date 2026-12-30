from fractions import Fraction as Q
def phi(u): return sum(u)+sum(min(u[a],u[b]) for a in range(len(u)) for b in range(a))
def greedy(y,R):
    # Alg.1 on x=y sorted; scalar state: committed service e, common level l, slack D recomputed from F and Phi
    n=len(y); R=Q(R); l=Q(0); t=Q(0); C=[]; lev=[]; F=Q(0)
    for j in range(n):
        e=l; N=n-j
        while e<y[j]:
            if N==1: t+=y[j]-e; F+=y[j]-e; e=y[j]; break
            done=y[:j]
            P=phi(done+[e]+[l]*(N-1)); D=F-R*P; assert D<=0
            gc=1+sum(p>e for p in done); gr=1+sum(p>l for p in done)+Q(N,2)
            commit = D<0 or gc>=N/R
            a=Q(1) if commit else (gr-N/R)/(gr-gc); b=(1-a)/(N-1)
            assert b<a
            ev=[(p-e)/a for p in done+[y[j]] if p>e]
            if b: ev+=[(p-l)/b for p in done+[y[j+1]] if p>l]
            if D<0 and N-R*gc>0: ev.append(-D/(N-R*gc))
            d=min(ev); t+=d; F+=N*d; e+=a*d; l+=b*d
            assert l<e
        C.append(t); lev.append(l)
        assert F==sum(C)+(N-1)*t
    assert F==sum(C) and F<=R*phi(y)
    return F,lev
g,_=greedy([Q(1),Q(3),Q(4),Q(5)],Q(9,4)); assert g==26+Q(196,143); print("paper example ok")
def plan(R):
    n=3*R; h=Q(1,R*R); Y=Q(R*R,2); y=[Q(1)]*R+[Y]*(2*R); S=Q(0); prev=[Q(0)]*n; sl=[]
    for i in range(1,n+1):
        u=y[:i]+[h]*(n-i)
        if i==R+1: u[R+1]=Q(1)
        ok=all(p<=v<=w for p,v,w in zip(prev,u,y)); assert ok
        s=sorted(u); ph=sum((n-k)*v for k,v in enumerate(s))
        if n<=30: assert ph==phi(u)
        T=sum(u); sl.append(R*ph-S-(n-i+1)*T); S+=T; prev=u
    Ph=sum((n-k)*v for k,v in enumerate(y))
    return S-Ph,min(sl),1+sl.index(min(sl)),y,Ph,sl
for R in range(2,61):
    x,m,i,y,Ph,sl=plan(R)
    assert x==Q(11,2)-Q(3,2*R)-Q(1,R*R)
    assert sl[R]==Q(7*R,2)-Q(15,2)+Q(3,2*R)
    if m<0: print("plan infeasible R",R,"at i",i)
    if R in(4,5,9,10,20,40):
        g,lev=greedy(y,R); ex=g-Ph; lm=lev[R]*(2*R-1)
        assert lm>=(R+Q(1,2))/(2*R-1) and ex>=lm*R>Q(R,2)
        print(R,"greedy",float(ex),"plan",x,float(x),"ratio",float(ex/x),"minslack",float(m),"i",i,"lm",float(lm),"early part",float(sum(lev[k]*(3*R-1-k) for k in range(R))),"rel extra",float(ex/Ph),float(x/Ph),flush=True)
