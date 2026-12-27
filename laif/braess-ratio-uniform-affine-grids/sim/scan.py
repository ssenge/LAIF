# numeric scan. grid with m x n cells, unit a, demand 1. chord u->v carries y.
import numpy as np, sys, time
def grid(m,n):
    id=lambda i,j:i*(n+1)+j
    E=[]
    for i in range(m+1):
        for j in range(n+1):
            if j<n:E.append((id(i,j),id(i,j+1)))
            if i<m:E.append((id(i,j),id(i+1,j)))
    return (m+1)*(n+1),np.array(E)
EPS=1e-9
def solve(V,E,B,rhs,act):
    # x_e=max(0,p_t-p_h); semismooth Newton with leak EPS
    for it in range(60):
        w=np.where(act,1.0,EPS)
        L=(B.T*w)@B
        p=np.zeros(V); p[:-1]=np.linalg.solve(L[:-1,:-1],rhs[:-1])
        new=(B@p)>0
        if (new==act).all(): return p,act,True
        act=new
    return p,act,False
def scan(m,n,Y,tl=50):
    t0=time.time()
    V,E=grid(m,n);B=np.zeros((len(E),V));k=np.arange(len(E));B[k,E[:,0]]=1;B[k,E[:,1]]=-1
    r0=np.zeros(V);r0[0]=1;r0[-1]=-1
    p0,a0,ok=solve(V,E,B,r0,np.ones(len(E),bool));R=p0[0]-p0[-1];assert ok
    best=[];bad=0;N=m+n
    for u in range(V):
        iu,ju=divmod(u,n+1)
        for v in range(V):
            iv,jv=divmod(v,n+1);D=iv+jv-iu-ju
            if D<=0: continue
            if time.time()-t0>tl: return R,sorted(best,reverse=True)[:4],bad,'TIMEOUT'
            a=a0;loc=(-9,)
            for y in Y:
                r=r0.copy();r[u]-=y;r[v]+=y
                p,a,ok=solve(V,E,B,r,a)
                if not ok: bad+=1;a=a0;continue
                z=p[v]-p[u]
                if z<0: continue
                q=(p[0]-p[-1]-R)/(R+N/D*z)
                loc=max(loc,(q,(iu,ju),(iv,jv),y,round(z,4)))
            best.append(loc)
    return R,sorted(best,reverse=True)[:4],bad,'ok'
if __name__=='__main__':
    Y=[.08,.12,.16,.2,.24,.28,.33,.4,.5,.7]
    for a in sys.argv[1:]:
        m,n=map(int,a.split('x'));R,b,bad,s=scan(m,n,Y)
        print(m,n,'R=%.5f'%R,s,'bad',bad);[print('   ',x) for x in b]
