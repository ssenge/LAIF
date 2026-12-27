"""Exact certificates (python-flint integer polynomials).
usage: cert.py N K_num K_den al_num al_den     proves for degree N, all real-rooted f with positive coefficients:
 Q: x_j x_{j+-1}^2 (delta_j+delta_{j+-1}) <= al delta_j
 A: x_k x_{k+1}^2 (delta_k+delta_{k+1}) + x_k x_{k-1}^2 (delta_k+delta_{k-1}) <= K delta_k,  N/2<=k<=N-1
Window a_{l+i}=const*C(N,l+i)*e_i(z)/C(N-l,i), z_1..z_{N-l}>0 = 1/(zeros of f^(l)).
Substitute z=(t0,t0+t1,...): all coefficients >=0 is a proof."""
import sys, time
from math import comb, lcm
from flint import fmpz_mpoly_ctx, Ordering
N=int(sys.argv[1])
def window(l):
    m=N-l; ctx=fmpz_mpoly_ctx.get([f't{i}' for i in range(m)],Ordering.lex)
    z=[]; s=ctx.constant(0)
    for t in ctx.gens(): s=s+t; z.append(s)
    e=[ctx.constant(1)]
    for v in z: e=[(e[i] if i<len(e) else 0)+(e[i-1]*v if i else 0) for i in range(len(e)+1)]
    D=1
    for i in range(m+1): D=lcm(D,comb(m,i))
    return {l+i:e[i]*(D//comb(m,i)*comb(N,l+i)) for i in range(m+1)}
def d(a,j):   # delta_j*a_{j-1}a_j a_{j+1}, delta_j=lam_{j-1}+lam_{j+1}-2lam_j, lam_i=(i+1)a_{i+1}/a_i
    top=a[j+2] if j+2<=N else 0
    return j*a[j]*a[j]*a[j+1]+(j+2)*top*a[j-1]*a[j]-2*(j+1)*a[j+1]*a[j+1]*a[j-1]
def check(name,P):
    c=P.coeffs(); m=min(c); print(name,'terms',len(c),'min coeff',m,'PASS' if m>=0 else 'FAIL',round(time.time()-t0,1),flush=True)
    return m>=0
def sides(a,k):   # R=(..)*C^3, L=(..)*A^3
    A,C,dk=a[k-1],a[k+1],d(a,k)
    R=A*a[k+2]*(a[k+2]*dk+A*d(a,k+1)) if k+2<=N else 0
    L=C*a[k-2]*(a[k-2]*dk+C*d(a,k-1)) if k>=2 else 0
    return A,C,dk,R,L
if __name__=='__main__':
    Kn,Kd,An,Ad=map(int,sys.argv[2:6]); t0=time.time(); ok=True
    for j in range(2,N):
        A,C,dj,R,L=sides(window(j-2),j)
        ok&=check(f'Q- {j}',An*dj*A**3-Ad*L)
    for j in range((N+1)//2,N-1):
        A,C,dj,R,L=sides(window(j-2),j)
        ok&=check(f'Q+ {j}',An*dj*C**3-Ad*R)
    for k in range((N+1)//2,N):
        A,C,dk,R,L=sides(window(k-2),k)
        ok&=check(f'A {k}',(Kn*C**3*dk-Kd*R)*A**3-Kd*L*C**3)
    # numeric side conditions
    from fractions import Fraction as F
    ok=bool(ok); x=lambda j:F(j*(N-j),(j+1)*(N-j+1)); X=max(x(j) for j in range(1,N))
    ok&=(2*X**5+F(An,Ad)*X**2<=1); print('X',X,'2X^5+al X^2',float(2*X**5+F(An,Ad)*X**2))
    import math; print('threshold p0 = 2+2 ln K/(3 ln(1/X)) =',2+2*math.log(Kn/Kd)/(3*math.log(1/X)))
    print('N',N,'ALL PASS' if ok else 'FAILED')
