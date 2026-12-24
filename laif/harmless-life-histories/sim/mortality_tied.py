# food = killed prey, same predators kill and gain. Kill windows: age 1 (loss d1, food f1), age 2 (loss d2, food f2); prey breed 4; predators kill+gain at 2, breed at 4. b1*=1
import numpy as np
rng=np.random.default_rng(4)
def rad(d1,d2,f1,f2,yc,s1,s2):
    A=4;C=np.zeros((A+1,3,3))           # v1, v2, F ; E(t)=v2(t-2) (c absorbed in yc)
    B=[np.zeros((3,3)) for _ in range(9)]
    B[4][0,0]+=1/(1+s1);B[4][1,1]+=1/(1+s2);B[2][1,2]+=yc/(1+s2)
    B[2+3][0,1]-=d1/(1+s1);B[2+2][0,1]-=d2/(1+s1)
    B[1][2,0]+=f1;B[2][2,0]+=f2
    B[2][2,1]-=f1*d1/2+f2*d2/2;B[3][2,1]-=f2*d1
    A=8;M=np.zeros((3*A,3*A))
    for h in range(1,9): M[:3,3*(h-1):3*h]=B[h]
    M[3:,:-3]=np.eye(3*A-3);return max(abs(np.linalg.eigvals(M))),abs(np.linalg.det(np.eye(3)-sum((-1.)**h*B[h] for h in range(9))))
k=0
for _ in range(400):
    d1,d2,f1,f2,s1,s2=rng.uniform(.05,2,6);X=(d1-d2)*(f2-f1)+s1*(f2*d1-f1*d1/2-f2*d2/2)
    if X<=.02: continue
    k+=1;y=s1*s2/X
    assert rad(d1,d2,f1,f2,y,s1,s2)[1]<1e-9 and rad(d1,d2,f1,f2,1.05*y,s1,s2)[0]>1
print("parity threshold ok",k)
s1=s2=1.;F=1.;D=1.                       # totals fixed, d2=eps: threshold -> s1 s2/(D F (1+s1))=1/2
for eps in (.3,.1,.01,.001):
    X=(D-2*eps)*F+s1*(F*(D-eps)-F*eps/2);print(eps,"threshold",s1*s2/X,"radius 3% above",rad(D-eps,eps,0,F,1.03*s1*s2/X,s1,s2)[0])
# equal value per kill (constant conversion): gain in FERTILITY can destabilize at strong coupling; gain in SURVIVAL (E also sees half the gain of its own window) cannot
def rad4(d,y,s1,s2,surv):
    B=[np.zeros((4,4)) for _ in range(5)]          # v1,v2,F,E ; kills of loss d[m] at age m+1, food=d[m]
    m=len(d);T=4
    B[4][0,0]=1/(1+s1);B[4][1,1]=1/(1+s2);B[2][1,2]=y/(1+s2);B[2][3,1]=1;B[0][3,2]=y/2*surv
    for i,x in enumerate(d):
        B[T-i-1][0,3]-=x/(1+s1);B[i+1][2,0]+=x;B[0][2,3]-=x*x/2
        for k in range(i): B[i-k][2,3]-=x*d[k]
    I=np.linalg.inv(np.eye(4)-B[0]);M=np.zeros((16,16))
    for h in range(1,5): M[:4,4*(h-1):4*h]=I@B[h]
    M[4:,:-4]=np.eye(12);return max(abs(np.linalg.eigvals(M)))
r=[[],[]]
for _ in range(3000):
    d=rng.uniform(0,2,3);y=np.exp(rng.uniform(-3,4));s=rng.uniform(.01,2,2)
    for q in (0,1): r[q].append(rad4(d,y,*s,q))
print("constant conversion: max radius, fertility gain %.3f, survival gain %.5f"%(max(r[0]),max(r[1])));assert max(r[1])<1<max(r[0])
