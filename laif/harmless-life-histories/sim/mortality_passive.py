# same-contact predation. prey n1(a), predators n2(b); contacts kappa(a,b). conversion of reproductive value -> V decreases, any timing.
import numpy as np
rng=np.random.default_rng(3)
def run(conv,seed,T=60,dt=.05,A=4.,plot=False):
    rng=np.random.default_rng(seed);N=int(A/dt);a=(np.arange(N)+.5)*dt
    q=np.array([.15,.15]);b=np.ones(2)
    ph=np.zeros((2,N));                                   # share of births at equilibrium by age
    for i in range(2):
        T0=[3.9,3.9][i];ph[i]=np.exp(-((a-T0)/.08)**2/2);ph[i]/=ph[i].sum()
    M=np.array([.1,.1]);ns=np.exp(-M[:,None]*a)            # equilibrium densities per b*=1
    w=1-np.cumsum(ph,1)+ph;v=w/ns
    if conv=='value':
        K=sum(rng.uniform(0,6)*np.exp(-((a[:,None]-rng.uniform(.3,3.5))**2+(a[None]-rng.uniform(.3,3.5))**2)/(2*.15**2)) for _ in range(4))
        loss=K; gain=K*v[0][:,None]/v[1][None]           # theta=1: v1 loss = v2 gain
    else:                                                  # young predators kill, food pays off in old predators only (they get food, others kill)
        k=lambda x,s=.1:np.exp(-((a-x)/s)**2/2)
        loss=6*np.outer(k(1.),k(1.95)); gain=np.outer(k(1.),k(3.7))*6
    L=loss*ns[1]*dt; G=(gain*ns[0][:,None])*dt
    u=1+.3*np.sin(2*np.pi*a/3.9+np.array([[0.],[1.5]]))
    Vs=[];h=lambda x:x-1-np.log(x);bs=[]
    for t in range(int(T/dt)):
        Vs.append((w*ns*0+w*h(u)).sum()*dt)
        e1=-L@(u[1]-1); e2=G.T@(u[0]-1)
        B=(ph*u).sum(1); u=u*np.exp(dt*np.array([e1,e2]))
        x=B.copy()
        for _ in range(30): x=x-(x*np.exp(q*(x-1))-B)/(np.exp(q*(x-1))*(1+q*x))
        u=np.concatenate([x[:,None],u[:,:-1]],1);bs.append(x)
    return np.array(Vs),np.array(bs),L.sum(1).max(),G.sum(0).max(),(L.sum(),G.sum())
if __name__=="__main__":
    for s in range(6):
        for dt in (.05,.025):
            V,b,*_=run('value',s,dt=dt);print(s,dt,"V0 %.4f Vend %.5f max step rise/dt %.1e"%(V[0],V[-1],np.diff(V).max()/dt),"strengths",[np.round(x,2) for x in _[2]])
    V,b,*_=run('timed',0);print("control V",V[0],V[len(V)//2],V[-1],"range b last",np.ptp(b[-80:],0),_[2])
