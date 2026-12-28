"""Cross-checks of PROOF.md: Theorems 1-3 on random pairs, and the constant eta_p. Floating point, not proof."""
import numpy as np, sys
from jac import conv,score,jac
def Q(u,v,p):
    a,b=np.abs(u)[:,None],np.abs(v)[None,:]; x=np.log(a/b)
    k=np.where(np.abs(x)<1e-6,2*(p-1)/p,np.sinh((p-1)*x)/np.where(np.abs(x)<1e-6,1,np.sinh(p*x/2)))
    return (np.sign(u)[:,None]*np.sign(v)[None,:]*(a*b)**(p/2)*k).sum()
def eta(p):
    x=np.linspace(1e-3,300 if p<1.2 else 60,400000); e=np.exp
    # divided by e^{px}/2 to avoid overflow
    num=(e(x-p*x)-e(-x-p*x))-(e(-x)-e(x-2*p*x))/(p-1); return (num/(1-e(-2*p*x))).max()
def eps2(s,p): return Q(s,s,p)/(len(s)*2*(p-1)/p*(np.abs(s)**p).sum())
if __name__=="__main__":
    rng=np.random.default_rng(5); W={}
    for p in (1.02,1.1,1.25,1.5,1.75,1.9): print("eta",p,round(eta(p),5),"factor",round(1/(1+eta(p)),5))
    def upd(k,x): W[k]=min(W.get(k,9e9),x)
    for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 1500):
        n=rng.integers(3,7); p=rng.uniform(1.05,1.98); sc=np.exp(rng.normal())
        al=np.sort(rng.normal(size=n)*np.exp(rng.normal(size=n))); be=np.sort(rng.normal(size=n)*np.exp(rng.normal(size=n)))*sc
        if min(np.diff(al).min(),np.diff(be).min())<.02: continue
        F=lambda a:(np.abs(score(a))**p).sum(); I=lambda a:F(a)**(-1/(p-1))
        g,A,B=jac(al,be); s,t=score(al),score(be); es,et=eps2(s,p),eps2(t,p)
        upd("eps2>=0",es); upd("eta-eps2",eta(p)-es) if _%20==0 else None
        upd("thm all pairs",I(g)/(I(al)+I(be))*(1+np.sqrt(max(es,0)*max(et,0))))
        # the operator bound for arbitrary mean-zero vectors
        u=rng.normal(size=n)**3; v=rng.normal(size=n)**3; u-=u.mean(); v-=v.mean(); N=(abs(u)**p).sum()+(abs(v)**p).sum()
        upd("operator bound",N*(1+p*Q(u,v,p)/((p-1)*n*N))**(p-1)/(abs(A@u+B@v)**p).sum())
        h=np.sort(np.concatenate([al[:n//2],-al[:n//2],[0]*(n%2)]))
        if np.diff(h).min()>.02: upd("one symmetric",I(jac(h,be)[0])/(I(h)+I(be)))
        upd("mirror",I(jac(al,-al[::-1])[0])/(2*I(al)))
        d=np.sort(np.roots(np.polyder(np.poly(al))).real); upd("derivative",((n-1)/n)**(2-p)*((n-2+es)/n)**(p-1)*F(al)/F(d))
    print(W); assert all(v>-1e-6 if k in("eps2>=0","eta-eps2") else v>1-1e-6 for k,v in W.items())
