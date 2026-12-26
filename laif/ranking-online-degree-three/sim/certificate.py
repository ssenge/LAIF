"""Exact rational certificate: Ranking is >= c competitive for online degree <= 3 (see README.md).
usage: python certificate.py [K]   (K = 120 grid cells; the gain function g below is a 40-step function in thousandths)"""
import sys
from fractions import Fraction as F
K=int(sys.argv[1]) if len(sys.argv)>1 else 120
GTHOUSANDTHS=[457, 457, 457, 457, 457, 457, 457, 457, 457, 457, 457, 515, 526, 539, 552, 564, 577, 589, 602, 615, 631, 646, 657, 688, 705, 720, 734, 751, 770, 787, 805, 822, 839, 859, 879, 899, 920, 941, 996, 1000]
g0=[F(z,1000) for z in GTHOUSANDTHS]
for i in range(1,len(g0)): g0[i]=max(g0[i],g0[i-1])
N=len(g0); assert K%N==0; g=[g0[i*N//K] for i in range(K)]
w=F(1,K); x=[i*w for i in range(K+1)]
G=[F(0)]
for v in g: G.append(G[-1]+v*w)
H=G[K]
e=[None]*(K+1); cores=[]; pen=[]
emin=[F(0)]*(K+1)
best=[F(0)]*(K+1)
PQ=[]
for i in range(K+1):            # t = x_i
    P=[F(0)];q=[]
    for j in range(K):          # Psi = h-H on cell j, linear: A+B*(y-t)^+
        A=G[i]+1-g[j]-H; B=g[j] if j>=i else F(0)
        y0,y1=x[j],x[j+1]
        P.append(P[-1]+w*(A+B*((y0+y1)/2-x[i])))
        I0=(2*y1-y1*y1)-(2*y0-y0*y0); I1=(y1*y1-F(2,3)*y1**3)-(y0*y0-F(2,3)*y0**3)
        q.append(A*I0+B*(I1-x[i]*I0))
    Q=[F(0)]*(K+1)
    for j in range(K-1,-1,-1): Q[j]=Q[j+1]+q[j]
    PQ.append((P,Q))
    p=max(g[max(0,i-1):min(K,i+1)])*w*w/4       # kink penalty, t inside an adjacent cell
    for s in range(K+1): best[s]=min(best[s],P[K]-P[s]-p)
for s in range(K+1): emin[s]=min(best[s],emin[s-1] if s else F(0))
E_=lambda a: emin[min(a+1,K)]
m=None
for i in range(K+1):
    P,Q=PQ[i]; p=max(g[max(0,i-1):min(K,i+1)])*w*w/2
    P=[float(z) for z in P] if False else P
    for hi in range(K+1):
        for lo in range(hi+1):
            v=H+(1-x[hi])*(P[hi]-P[lo])+Q[hi]+x[hi]*E_(lo)+x[lo]*E_(hi)-p
            if m is None or v<m: m=v; am=(i,hi,lo)
print('g*1000 =',[int(z*1000) for z in g0]); print('certified ratio >=',float(m),'exact',m,'argmin',am,'H',float(H),'e(1)',float(emin[K]))
