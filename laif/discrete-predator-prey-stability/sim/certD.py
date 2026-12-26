# d>=1: th0=1/n (n=eta), v=n/(2-n), e=1-v; r=th/2-1.  Pieces of (m,q) in n.  usage: certD.py piece(1..4)
import sympy as sp, time, sys
from bern import certify
R=sp.Rational; n,t,k,a,s,u,U=sp.symbols('n t k a s u U'); T0=time.time(); OK=[]
PC={1:(R(77,100),R(19,20),R(1,2),R(2,3)),2:(R(4,5),R(17,20),R(2,5),R(1,2)),3:(R(4,5),R(4,5),R(1,4),R(2,5)),4:(R(4,5),R(7,10),R(0),R(1,4))}
pc=int(sys.argv[1]); m,q,n0,n1=PC[pc]; e=2*(1-n)/(2-n); v=n/(2-n)
up21=lambda z:z*(6+z)/(6+4*z)
up32=lambda z:z*(30+21*z+z*z)/(3*(10+12*z+3*z*z))
up43=lambda z:z/(1+z/(2+z/(3+4*z/(4+4*z/(5+9*z/(6+9*z/7))))))
C=lambda x:1+m*x+q*x*x
def II(u,U,th,up):          # upper bound for II, all denominators positive
    w=u+e;W=U+e; y=w/((1+u)*W)
    return (1-m)*(U-u)+(th/2-1)*(U*U-u*u)+e*up(y-1)+v*up(1/(1+u)-1)+(w/W)*(1-th*U)*((1+u)*C(U)-C(u))
def go(name,F,sub,vs,box,skip=None):
    num,den=sp.fraction(sp.cancel(sp.together(F.subs({x:y for x,y in sub.items() if x!=n},simultaneous=True).subs(n,sub.get(n,n)))))
    mid={x:R(lo)+(R(hi)-R(lo))*R(3,7) for x,(lo,hi) in zip(vs,box)}
    dv=den.subs(mid); num=num*sp.sign(dv)                          # sign of the denominator is fixed on the domain (certified below)
    P=sp.Poly(sp.expand(num),*vs); mn=[min(z[i] for z in P.monoms()) for i in range(len(vs))]
    P=sum(c*sp.prod([x**(i-j) for x,i,j in zip(vs,z,mn)]) for z,c in P.terms())
    D=sp.Integer(1)
    for f,_ in sp.factor_list(den)[1]:
        g=f*sp.sign(f.subs(mid)); r=certify(g,vs,box,skip=skip)
        if r[0] is not True: print('  den factor',g,r)
        OK.append(r[0])
    r=certify(P,vs,box,skip=skip); OK.append(r[0]); print(name,mn,r,'%.1fs'%(time.time()-T0),flush=True)
bn=(n0,n1); I=(0,1); K=2
def quad(name,F):                       # F(u,U,n) >= 0 on the sign quadrants given in name
    for sg in name.split()[1].split(','):
        nm=name.split()[0]+' '+sg
        if sg=='++': go(nm+' u=Uk',F,{U:n*a,u:n*a*k},[a,k,n],[I,I,bn]); (go(nm+' U=uk',F,{u:n*a,U:n*a*k},[a,k,n],[I,I,bn]) if nm[0]=='A' else 0)
        if sg=='C+': go(nm+' U=uk',F,{u:n*a,U:n*a*k},[a,k,n],[I,I,bn])
        if sg=='--':
            go(nm+' u=Uk',F,{U:-e*t,u:-e*t*k},[t,k,n],[I,I,bn])
            if nm[0]=='D': go(nm+' U=uk',F,{u:-e*t,U:-e*t*k},[t,k,n],[I,I,bn])
            else:       # near u=U=-e use w=k*W, W=e*a
                go(nm+' U=uk,t<=1/2',F,{u:-e*t,U:-e*t*k},[t,k,n],[(0,R(1,2)),I,bn])
                S={u:-e*(1-a*k),U:-e*(1-a)}; sk=lambda b:b[0][0]*b[1][0]>=R(1,2)
                if n0>0: go(nm+' w=Wk,w<=e/2',F,S,[a,k,n],[I,I,bn],skip=sk)
                else:
                    go(nm+' w=Wk,k>=1/4',F,S,[a,k,n],[I,(R(1,4),1),bn],skip=sk)
                    go(nm+' w=Wk,n=ks',F,{**S,n:k*s},[a,k,s],[I,(0,R(1,4)),I]); go(nm+' w=Wk,k=ns',F,{u:-e*(1-a*n*s),U:-e*(1-a)},[a,s,n],[I,I,bn])
        if sg in('+-','-+'):
            p,g=(u,U) if sg=='+-' else (U,u)
            if n0>0:
                go(nm+' t=ak',F,{p:n*a,g:-e*a*k},[a,k,n],[I,I,bn]); go(nm+' a=tk',F,{p:n*t*k,g:-e*t},[t,k,n],[I,I,bn])
            else:
                go(nm+' t=nak',F,{p:n*a,g:-e*n*a*k},[a,k,n],[I,(0,K),bn])
                go(nm+' n=tk+s',F,{p:t*k,g:-e*t,n:t*k+s},[t,k,s],[I,(0,R(1,K)),bn],skip=lambda b:b[0][0]*b[1][0]+b[2][0]>=n1)
if __name__=='__main__':
    # (I): N<=0
    w=u+e;W=U+e;d=U-u;C0=1-m*e+q*e*e
    z=sp.symbols('z'); H=sp.cancel((z-up43(z))/z**2).subs(z,-d/W)/W**2      # h(z)/d^2 >= H
    F=-(W*(-(2*q*U+m-q*e)/2+q*d/3)+C(U)-m-q*(U+u)-e*C0*W*H)
    part=sys.argv[2] if len(sys.argv)>2 else 'IDA1A2BC'         # part A split so that every run stays below a minute
    if 'I' in part: go('I',F,{u:-e+(n+e)*a,U:-e+(n+e)*k},[a,k,n],[I,I,bn])
    E=(1+u)*C(U)-C(u); FA=-II(u,U,1/n,up32)
    if 'D' in part: quad('D --',-((U*U-u*u)/2-(w/W)*U*E))
    if 'A1' in part: quad('A ++,+-,-+',FA)
    if 'A2' in part: quad('A --',FA)
    if 'B' in part: quad('B ++,-+',-II(u,U,1/U,up21))
    if 'C' in part: quad('C C+,+-',-II(u,U,1/u,up21))
    print('piece',pc,part,'all certified:',all(x is True for x in OK),len(OK))
    assert all(x is True for x in OK)
