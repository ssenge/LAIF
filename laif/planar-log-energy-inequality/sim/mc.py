"""Monte Carlo check of (**): E log|z-w| + E log|C(z)-C(w)| >= -1/2, mu = disjoint uniform disks (a_i, s_i, mass m_i)."""
import math,random,cmath
def run(D,n=60000):
    tot=sum(d[2] for d in D); D=[(a,s,m/tot) for a,s,m in D]
    def pt():
        a,s,m=random.choices(D,[d[2] for d in D])[0]; z=a+s*math.sqrt(random.random())*cmath.exp(2j*math.pi*random.random())
        c=0
        for b,t,q in D: c+= q*(z-b).conjugate()/t**2 if b==a else q/(z-b)
        return z,c
    S=T=A=0
    for _ in range(n):
        z,c=pt(); w,d=pt(); x=math.log(abs(z-w))+math.log(abs(c-d)); S+=x; T+=x*x; A+=(abs(c)**2+abs(d)**2)/2
    return S/n,math.sqrt((T/n-(S/n)**2)/n),A/n
if __name__=="__main__":
    random.seed(3)
    print("disk",run([(0j,1,1)])); print("two touching",run([(0j,1,1),(2+0j,1,1)])); print("big+small",run([(0j,1,1),(1.11+0j,.1,.01)]))
    print("three",run([(0j,1,1),(2+0j,1,1),(1+1.7321j,1,1)])); print("uneven density",run([(0j,1,1),(1.31+0j,.3,.6)]))
    worst=9
    for _ in range(40):
        D=[]
        while len(D)<random.choice([2,3,5,8]):
            a=complex(random.uniform(-2,2),random.uniform(-2,2)); s=random.uniform(.1,1)
            if all(abs(a-b)>s+t for b,t,_ in D): D.append((a,s,s*s*random.choice([1,1,random.uniform(.05,4)])))
            elif random.random()<.05: break
        if D: r=run(D,8000); worst=min(worst,r[0]+.5)
    print("min of (**) deficit over random configurations",worst)
