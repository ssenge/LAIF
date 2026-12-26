# the rational bounds of the logarithm: exact sign of the derivative of the difference, no pole for z > -1
import sympy as sp
z=sp.symbols('z')
B={'lower, z>=0':(3*z*(2+z)/(6+6*z+z*z),-z**4/((1+z)*(6+6*z+z*z)**2)),
 'up21':(z*(6+z)/(6+4*z),z**3/((1+z)*(3+2*z)**2)),
 'up32':(z*(30+21*z+z*z)/(3*(10+12*z+3*z*z)),z**5/((1+z)*(10+12*z+3*z*z)**2)),
 'up43':(z/(1+z/(2+z/(3+4*z/(4+4*z/(5+9*z/(6+9*z/7)))))),z**7/((1+z)*(4*z**3+30*z**2+60*z+35)**2)),
 'minus ln(1+u), d<=1':(None,None)}
for k,(f,d) in B.items():
    if f is None:
        g=-z+z*z*(3+z)/(6*(1+z)); assert sp.simplify(sp.diff(g,z)+1/(1+z)-z**3/(3*(1+z)**2))==0
    else:
        assert f.subs(z,0)==0 and sp.simplify(sp.diff(f,z)-1/(1+z)-d)==0
        den=sp.Poly(sp.denom(sp.cancel(sp.together(f))),z); assert all(r<(0 if k[0]=='l' else -1) for r in den.real_roots())
    print(k,'ok')
print('all certified')
