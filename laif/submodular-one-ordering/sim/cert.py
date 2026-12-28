# Tangent rule, Theorem 3: step function m_0 >= m_1 >= ... on cells [j/N,(j+1)/N]. Conditions, checked cell by cell:
#  (E) m_j + (j+1)/N <= (1-1/rho)(1+sqrt(j/N))^2      (T) (m_i+(i+1)/N) g(rho-1-m_i, j/N)/rho <= m_j   for all i,j
# "find": float iteration and smallest rho. "check": exact rational test of a stored certificate (square roots rounded in the safe direction).
# usage: cert.py outdir   (writes the tables cert_*.json to outdir)
import sys,json,math
from fractions import Fraction as Q
def find(rho,N,extra=0.0,np=None):
    import numpy as np
    w=np.arange(N)/N;U=1/(1-w);m=np.zeros(N)
    for it in range(400):
        B=rho-1-m
        if B.min()<=0:return None
        S=1/(np.sqrt(rho)+np.sqrt(B))**2;M=np.zeros(N)
        for i in range(N):
            r=np.sqrt(rho*B[i]);d=np.maximum(U-rho,1e-300);g=np.where(U-rho>=r,(1-w)*d/(d+B[i]),S[i]);M=np.maximum(M,(m[i]+w[i]+1/N)/rho*g)
        if (M+extra+w+1/N>(1-1/rho)*(1+np.sqrt(w))**2).any():return None
        if (M+extra<=m).all():return m
        m=np.maximum(m,M+2*extra)
    return None
def lsqrt(x,d=10**12):return Q(math.isqrt(x.numerator*d*d//x.denominator),d)   # rounded down
def check(rho,m):
    N=len(m);m=[Q(x) for x in m];assert all(a>=b>=0 for a,b in zip(m,m[1:]+[Q(0)]))
    slackE=min((1-1/rho)*(1+Q(j,N)+2*lsqrt(Q(j,N)))-m[j]-Q(j+1,N) for j in range(N));assert slackE>=0
    slackT=Q(1)
    for i in range(N):
        B=rho-1-m[i];assert B>0;P=(m[i]+Q(i+1,N))/rho;S=1/(rho+B+2*lsqrt(rho*B))
        for j in range(N):
            d=Q(N,N-j)-rho
            g=(1-Q(j,N))*d/(d+B) if d>0 and d*d>=rho*B else S
            t=m[j]-P*g;assert t>=0,(i,j);slackT=min(slackT,t)
    return float(slackE),float(slackT)
if __name__=='__main__':
    for N in (200,400,800,1600,3200):
        l,h=1.33,1.45
        while h-l>1e-5:
            x=(l+h)/2
            if find(x,N) is None:l=x
            else:h=x
        print('N',N,'smallest rho',round(h,5),flush=True)
    for num,den,N in ((137,100,300),(34,25,1000),(34,25,2000),(1359,1000,3000)):
        m=find(num/den,N,1e-6)
        if m is None:print(num,den,N,'no certificate');continue
        m=[str(Q(math.ceil(float(x)*10**6),10**6)) for x in m]
        try:s=check(Q(num,den),m)
        except AssertionError as e:print(num,den,N,'exact check failed',e,flush=True);continue
        print('EXACT certificate rho',num,'/',den,'N',N,'slacks',s,flush=True);json.dump(dict(rho=[num,den],m=m),open(sys.argv[1]+f'/cert_{num}_{den}_{N}.json','w'))
