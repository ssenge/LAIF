"""c = sum over patterns of m silent steps of prod(Lambda) * h(b); E tau ~ N^m / c."""
import os, subprocess
import numpy as np
def h_grid(al,w,n=200001):
    x=np.linspace(0,1,n); h=1-x
    for _ in range(4000):
        a=np.interp(al*x,x,h); y=al*x+w; b=np.where(y<1,np.interp(np.minimum(y,1),x,h),0.)
        new=(1-x)*a+x*b; new[0]=1
        if abs(new-h).max()<1e-13: break
        h=new
    return lambda b:float(np.interp(b,x,h)) if b<1 else 0.
def const(al,w,T=400,D=60):
    g=w/(1-al); assert g>1; m=1
    while al**m*g>=1: m+=1
    h=h_grid(al,w); tot=0; pats=[]
    def lam(y):  # y: history of 0/1, latest last, before it only spikes; sum of silent weights over reset neurons
        p=0.; s=0.; k=0; full=[1]*T+y
        for v in reversed(full):       # reset at that step, p = potential gained since
            if v: s+=max(0.,1-p)
            p+=w*al**k*v; k+=1
        return s
    def b(y): return g-w*sum(al**k for k,v in enumerate(reversed(y)) if v==0)
    def rec(y,j,W):
        nonlocal tot
        W*=lam(y); y=y+[0]; j+=1
        if b(y)<1:
            assert j==m; tot+=W*h(b(y)); pats.append((y,W,h(b(y)))); return
        if j==m: return
        for gap in range(D): rec(y+[1]*gap,j,W)
    rec([],0,1.); return m,tot,pats,lam([])
if __name__=="__main__":
    for al,w,Ns in [(0.38,0.8,(100,400,1600)),(0.5,0.55,(100,400,1600)),(0.56,0.8,(50,100,200)),(0.7,0.45,(50,100,200)),(0.8,0.24,(50,100,200)),(0.66,0.8,(20,40))]:
        m,c,p,l=const(al,w); print(f"alpha={al} w={w} gamma={w/(1-al):.4f} m={m} Lambda*={l:.4f} c={c:.5f} patterns={len(p)}")
        for N in Ns:
            R=1500; t=np.array(subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), "sim"),str(al),str(w),str(N),str(R),"7"],capture_output=True,text=True).stdout.split(),float)
            z=np.sort(t/t.mean()); ks=abs(1-np.exp(-z)-np.arange(1,R+1)/R).max()
            print(f"  N={N} mean/N^m*c={t.mean()/N**m*c:.3f} +- {t.std()/R**.5/N**m*c:.3f}  KS={ks:.3f} (5% level, fitted mean, {1.09/R**.5:.3f})",flush=True)
