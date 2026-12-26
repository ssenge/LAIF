# Theorem 3: iterate a priori bounds x<=M, y>=m on the interior attractor, then test S in D. Grid evaluation (not interval arithmetic).
import numpy as np, sys, time
def crit(r,s,a,b,itmax=60,full=False):
    c=a*b; p=(r-a*s)/(1-c); q=(s-b*r)/(1-c); Y=np.exp(s-1) if s>1 else s
    k=q if s<=1 else min(q,Y*np.exp((1-c)*(q-Y)))
    x1=min(p,1/(1-c)); lam=x1*np.exp((1-c)*(p-x1))
    M=np.exp(r-1); m=0.
    for it in range(itmax):
        # upper bound of ln x' over x<=M with y>=max(m,k(x/M)^b)
        lx=np.concatenate([np.linspace(np.log(M)-60,np.log(M),1500),np.log(M*np.linspace(.001,1,1500))]); x=np.exp(lx)
        yl=np.maximum(m,k*np.exp(b*(lx-np.log(M))))
        if m>0: yl=np.maximum(yl,m*np.exp((lx-np.log(lam))/a))   # from x<=lam (y/m)^a
        g=yl<=Y; lx,x,yl=lx[g],x[g],yl[g]
        M2=min(M,np.exp((lx+r-x-a*yl).max()))
        # lower bound of y' over admissible (x,y) with y+bx>=s: endpoints in y
        y0=np.maximum(yl,s-b*x); h=y0<=Y
        m2=(y0*np.exp(s-y0-b*x))[h].min()
        if s>1: m2=min(m2,(Y*np.exp(s-Y-b*x)).min())
        m2=max(m,m2)
        ok=bool((a*(2-s)*yl>(r-2)*(b*x+2-s)).all())
        if ok or (M-M2<1e-6*M and m2-m<1e-7): break
        M,m=M2,m2
    return (ok,M,m,Y,it) if full else ok
def thesis(r,s,a,b):
    e=np.exp(r-1); return (s-b*e)*np.exp(s-np.exp(s-1)-b*e)>(r-2)/a*(b*e/(2-s)+1)
def step(r,s,a,b): return b*np.exp(r-1)<s
if __name__=='__main__':
    rng=np.random.default_rng(3); t0=time.time(); R={}
    print('example',crit(3,.8,1.5,.25,full=True),thesis(3,.8,1.5,.25))
    while time.time()-t0<45:
        r=rng.uniform(2,6); s=rng.uniform(0,2); rho=rng.uniform(0,2); a=(r-rho)/s; c=rng.uniform(0,min(1,a*s/r)); b=c/a
        if a*b>=1 or s<=b*r: continue
        p=(r-a*s)/(1-c); q=(s-b*r)/(1-c)
        if not(p<2 and q<2 and (2-p)*(2-q)>c*p*q): continue
        key=('s<=1' if s<=1 else 's>1',int(r)); d=R.setdefault(key,[0,0,0,0]); C=crit(r,s,a,b); Th=thesis(r,s,a,b)
        d[0]+=1; d[1]+=C; d[2]+=Th; d[3]+=(Th and not C)
    for k in sorted(R): d=R[k]; print(k,'n',d[0],'new %.3f thesis %.3f thesis-only %d'%(d[1]/d[0],d[2]/d[0],d[3]))
