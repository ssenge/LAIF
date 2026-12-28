"""Checks for Theorem 1. (a) identities, symbolically. (b) best response of ANY algorithm against the adversary, exact DP over all states, small n."""
import sympy as sp, functools
s5=sp.sqrt(5); phi=(1+s5)/2; u=(1+sp.sqrt(3+2*s5))/2; w=u-1; t=sp.symbols('t')
assert sp.simplify(sp.expand(u*w-phi))==0
q=-u+(2+u-phi)*t**2+4*t*(1-t)+(1-t)**2-(u*t-w)**2
d=sp.Poly(sp.expand(q+phi**3*(t-1/phi)**2),t)
assert all(abs(sp.N(c,60))<1e-50 for c in d.all_coeffs())
U=float(u);D=float(1/phi)
def best(n):
    """max over nothing, min over algorithm of 2*ALG - rho0*2*OPT against the adversary; state: k, b, pend, z touched, phase2 flag"""
    @functools.lru_cache(None)
    def V(k,b,e,z,ph):   # e long jobs already run, z phase-2 zeros done; returns min of remaining cost - rho0*OPT
        rem=n-k-b-z; op=rem+b-e
        if op==0:
            a=n-b; return -U*(a*(a+1)/2+a*b+U*b*(b+1)/2)
        c=[]
        if b>e: c.append(U*op+V(k,b,e+1,z,ph))
        if rem:
            if ph: c.append(op+V(k,b,e,z+1,1)); c.append(U*op+V(k,b,e,z+1,1))
            else:
                c.append(op+V(k,b+1,e,z,int(b+1>=D*(n-k)-1e-12)))
                c.append(U*op+V(k+1,b,e,z,int(b>=D*(n-k-1)-1e-12)))
        return min(c)
    return V(0,0,0,0,0)
import sys; sys.setrecursionlimit(10000)
for n in list(range(1,13))+[20,30,45]:
    v=best(n)
    # Theorem 1: 2ALG - 2 rho0 OPT >= -(u^2+u+2) n - phi^3
    assert 2*v>=-(U*U+U+2)*n-float(phi)**3-1e-6
    print(n, round(2*v/n,4))
print("ok")
