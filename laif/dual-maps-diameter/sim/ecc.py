"""Dual eccentricity / n^(1/4) on uniform maps for extreme degree sequences."""
import sys,random,time
from maps import sample,dual_bfs
def fams(n):
    r=int(n**.5); A=int(n**(2/3)); dy={}
    k=2;J=int(__import__('math').log2(n))-1
    while k<n/J: dy[k]=max(1,int(n/J/k));k*=2
    def mix(A,s): 
        a=max(1,round(s*n/A)); return {2:(n-a*A)//2,A:a}
    return {"all 2":{2:n//2},"one face n/2":mix(n//2,.5),"sqrt n of sqrt n":{r:r},"A=n^2/3,s=n^-1/3":mix(A,n**(-1/3)),
      "A=n^1/2,s=n^-.4":mix(r,n**-.4),"dyadic all scales":dy,"power law 1.7":{c:max(0,int(.5*n*c**-2.7)) for c in range(2,int((.5*n)**(1/2.7))+1)},
      "90% degree 2, rest 2":{1:int(.9*n),2:n//20}}
rng=random.Random(int(sys.argv[2])); names=list(fams(1000)); nm=names[int(sys.argv[1])]; out=[]
for n,R in ((1000,40),(4000,16),(16000,7),(64000,3),(100000,2)):
    v=[]
    for _ in range(R):
        N,V,vert,face,F,*_r=sample(fams(n)[nm],rng)
        v+=[max(dual_bfs(face,F,face[rng.randrange(2*N)]))/N**.25 for _ in range(3)]
    out.append("%d: %.2f (max %.2f)"%(n,sum(v)/len(v),max(v)))
print("%-22s"%nm," | ".join(out))
