// Rigorous interval arithmetic in round-to-nearest: each operation is followed by an outward step of at least one ulp.
// For |x| normal, |x|*2^-52 is at least one ulp of x, and the exact result of an operation is within half an ulp; TINY covers underflow.
// Compile with -ffp-contract=off and without -ffast-math.
#pragma once
#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
const double EPS=2.220446049250313e-16,TINY=1e-300;
inline double up(double x){return x+(std::fabs(x)*EPS+TINY);}
inline double dn(double x){return x-(std::fabs(x)*EPS+TINY);}
struct I{double a,b;I(double x=0):a(x),b(x){}I(double l,double h):a(l),b(h){}};
inline I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));}
inline I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));}
inline I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I(dn(std::min({p,q,r,s})),up(std::max({p,q,r,s})));}
inline I operator/(I x,I y){if(y.a<=0){puts("division");exit(9);}double p=x.a/y.a,q=x.a/y.b,r=x.b/y.a,s=x.b/y.b;return I(dn(std::min({p,q,r,s})),up(std::max({p,q,r,s})));}
inline I hull(I x,I y){return I(std::min(x.a,y.a),std::max(x.b,y.b));}
// e^{-x}, x>=0: y=x/1024 is exact, Taylor polynomials of degree 7 (lower) and 8 (upper) for y<=1, then ten squarings; x>600: [0, 1e-260]
inline I expm(I x){
  auto one=[](double v)->I{ if(v>600)return I(0,1e-260); // e^{-600}<1e-260
    I y(v/1024),t(1),s(1);double lo=0;
    for(int n=1;n<=8;n++){t=t*y/I(n);s=(n&1)?s-t:s+t;if(n==7)lo=s.a;}
    I r(std::max(lo,0.0),s.b);for(int i=0;i<10;i++)r=I(std::max(dn(r.a*r.a),0.0),up(r.b*r.b));return r;};
  return I(one(x.b).a,one(x.a).b);}
typedef std::vector<I> P;
inline I ev(const P&c,I x){I r(0);for(int i=(int)c.size()-1;i>=0;i--)r=r*x+c[i];return r;}
inline P der(const P&c){P d;for(size_t i=1;i<c.size();i++)d.push_back(c[i]*I((double)i));return d;}
inline P thef(){return P{I(1),I(1)/I(2),I(11)/I(50),I(53)/I(100),I(0),I(0),I(9)/I(25),I(1)/I(10)};}
