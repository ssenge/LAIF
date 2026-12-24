"""Predator (1) and prey (2), food-species.md: the bound W, the best constant cull and the best admissible two-year pulse.
W by column generation: linear programme over mixtures of two-year pulses with E(s-th)+ <= E(b-th)+ on a grid of th.
Numerical maximization, not interval arithmetic."""
import numpy as np
from scipy.optimize import linprog, minimize
def sh(w,z):
    P,M,q,r=w["P"],w["M"],w["q"],w["r"]; x,y=z[:2],z[2:]
    return x*np.exp(q[0]*x-r[0]-P*y), y*np.exp(np.minimum(q[1]*y-r[1]+M*x[::-1],30))
def W(w,cols,n=121,it=25,tol=1e-6,nth=80):
    P,M,p,q,r=(w[k] for k in "PMpqr"); K2=r[1]/q[1]; th=np.r_[0,np.linspace(.15*K2,1.05*K2,nth)]
    Lm=0; g1=np.linspace(0,1.1*(r[0]+P*K2)/q[0],n); g2=np.linspace(0,1.3*K2,n); cols=[np.array(c,float) for c in cols if c is not None]
    A=p[0]*(g1[:,None]-g1[:,None]*np.exp(q[0]*g1[:,None]-r[0]-P*g2)); SB=g2[:,None]*np.exp(np.minimum(q[1]*g2[:,None]-r[1]+M*g1,30))
    for k in range(it):
        c=[]; G=[]
        for z in cols:
            a,b=sh(w,z); c.append((p[0]*(z[:2]-a).sum()+p[1]*(z[2:]-b).sum())/2)
            G.append((np.maximum(b-th[:,None],0)-np.maximum(z[2:]-th[:,None],0)).sum(1)/2)
        h=linprog(-np.array(c),A_ub=np.array(G).T,b_ub=np.zeros(len(th)),A_eq=np.ones((1,len(cols))),b_eq=[1],method="highs")
        lam=-h.ineqlin.marginals; f=lambda b:np.maximum(np.asarray(b)[...,None]-th,0)@lam
        obj=lambda z:-(p[0]*(z[:2]-sh(w,z)[0]).sum()+(p[1]*(z[2:]-sh(w,z)[1])+f(z[2:])-f(sh(w,z)[1])).sum())/2
        B=p[1]*(g2[:,None]-SB)+f(g2)[:,None]-f(SB)          # y,x'
        R=np.full((n,n),-1e18); arg=np.zeros((n,n),int)
        for j in range(n):
            t=A[:,j][:,None]+B[j][None,:]; m=t>R; R[m]=t[m]; arg[m]=j
        S=(R+R.T)/2; new=[]; T=S.copy()
        for _ in range(6):
            i,j=np.unravel_index(T.argmax(),T.shape); z=np.array([g1[i],g1[j],g2[arg[i,j]],g2[arg[j,i]]])
            T[max(0,i-9):i+10,max(0,j-9):j+10]=-1e9; T[max(0,j-9):j+10,max(0,i-9):i+10]=-1e9
            free=z>0
            def g(v): u=np.zeros(4); u[free]=np.abs(v); return obj(u)
            v=z[free]
            for _ in range(2): v=minimize(g,v,method="Nelder-Mead",options=dict(xatol=1e-9,fatol=1e-12,maxiter=1500)).x
            u=np.zeros(4); u[free]=np.abs(v); new.append((-obj(u),u))
        V=max(a for a,_ in new); 
        if V<-h.fun+tol: break
        cols+=[u for a,u in new if a>-h.fun+tol/2]
    mix=[(round(m,4),z.round(4).tolist(),sh(w,z)[1].round(4).tolist()) for m,z in zip(h.x,cols) if m>1e-6]
    return -h.fun,V,mix,[(round(a,3),round(l,4)) for a,l in zip(th,lam) if l>1e-6]
def pulse(w,mode,rng,tries=12):
    P,M,p,q,r=(w[k] for k in "PMpqr"); K=[(r[0]+P*(r[1]/q[1]))/q[0],r[1]/q[1]]
    def parts(z):
        x=z[:2]; y=z[2:]
        return x*np.exp(q[0]*x-r[0]-P*y), y*np.exp(q[1]*y-r[1]+M*x[::-1])
    def f(z): a,b=parts(z); return -(p[0]*(z[:2]-a).sum()+p[1]*(z[2:]-b).sum())/2
    def con(z):
        a,b=parts(z)
        return z-np.r_[a,b if mode=="even" else b[::-1]]
    cs=[] if mode=="V" else [dict(type="ineq",fun=con)]
    if mode=="const": cs+=[dict(type="eq",fun=lambda z:[z[0]-z[1],z[2]-z[3]])]
    best=(-1,None)
    for i in range(tries):
        z0=rng.uniform(0,1,4)*np.array([K[0],K[0]*(i%3>0),K[1],K[1]])
        if mode=="const": z0[1]=z0[0]; z0[3]=z0[2]
        s=minimize(f,z0,method="SLSQP",bounds=[(0,2*K[0]+1)]*2+[(0,2*K[1]+2)]*2,constraints=cs,options=dict(maxiter=300,ftol=1e-13))
        if (not cs or min(np.r_[con(s.x)] if mode!="const" else con(s.x))>-1e-8) and -s.fun>best[0]: best=(-s.fun,s.x)
    return best
if __name__=="__main__":
    rng=np.random.default_rng(1)
    base=dict(P=1.,p=np.array([6.,1.]),q=np.array([1.,1.]),r=np.array([2.,3.]))
    rows=[dict(base,M=M) for M in (.9,.98,.98783,1.,1.1,1.5)]+[dict(P=1.867,M=.805,p=np.array([7.22,1.]),q=np.array([.868,1.683]),r=np.array([-.103,2.43]))]
    for w in rows:
        Y=pulse(w,"const",rng,8); e=max((pulse(w,"even",rng,16) for _ in range(2)),key=lambda t:t[0]); best=max(Y[0],e[0])
        lo,up,mix,f=W(w,[Y[1],e[1],[1e-3]*4])
        print("M %.5f constant %.5f pulse %.5f W %.5f"%(w["M"],Y[0],e[0],up),"births",e[1].round(3).tolist(),"pulses in the mixture",len(mix),flush=True)
        assert up-lo<1e-5                                                     # column generation has converged
        assert best<=up+2e-5 and (sh(w,e[1])[1]<=e[1][2:]+1e-6).all()          # no admissible pulse above the bound
        assert (up-best<5e-5)==(w["M"]!=.98783),(up,best)                     # exact in all rows but the tie
    a=np.linspace(0,5,500001); t=3*(a*(1-np.exp(a-5))).max(); print("simple test: yield %.4f for every burden"%t); assert abs(t-8.15715)<1e-4
    w=rows[-1]; k=np.linspace(1,6,101); v=[pulse(dict(w,p=np.array([w["p"][0],a])),"V",rng,10)[0] for a in k]
    print("smallest bound with a fixed value per recruit %.4f at %.2f"%(min(v),k[int(np.argmin(v))])); assert min(v)>up+.1
