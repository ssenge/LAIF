// Rigorous check of Lemma 6 (usage: boxes A|B z|w). Every double op is followed by one nextafter outward.
// log/exp are own series with explicit tail bounds (no libm transcendental functions).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
typedef double D; const D INF=INFINITY;
static inline D dn(D x){return nextafter(x,-INF);} static inline D up(D x){return nextafter(x,INF);}
struct I{D a,b;};
static inline I pt(D x){return {x,x};}
static inline I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};}
static inline I operator-(I x,I y){return {dn(x.a-y.b),up(x.b-y.a)};}
static inline I operator*(I x,I y){D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;
  return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I operator/(I x,I y){if(!(y.a>0)){puts("div");exit(2);} return x*I{dn(1/y.b),up(1/y.a)};}
static I LN2;
static I logser(D m){ // m in [0.7,1.5]: 2 atanh(s), |s|<0.2, tail after s^23 term < 2 s^25/(25(1-s^2)) < 1e-18
  I s=(pt(m)-pt(1))/(pt(m)+pt(1)),s2=s*s,r=pt(0);
  for(int k=23;k>=1;k-=2) r=r*s2+pt(1)/pt(k);
  r=pt(2)*s*r; return r+I{-1e-18,1e-18};}
static I lg(D x){int e; D m=frexp(x,&e); if(m<0.7071){m*=2;e--;} return logser(m)+pt(e)*LN2;}
static I ex(D x){ // x<=0. x=k ln2+r, |r|<=0.36, 16 terms, tail <= 2*0.36^17/17! < 1e-21
  if(x<-700) return {0,1e-300};
  D k=nearbyint(x/0.6931471805599453); I r=pt(x)-pt(k)*LN2; if(!(r.a>-0.36&&r.b<0.36)){puts("red");exit(2);}
  I s=pt(1); for(int j=16;j>=1;j--) s=pt(1)+r*s/pt(j);
  s=s+I{-1e-21,1e-21}; D c=ldexp(1.0,(int)k); return {s.a*c,s.b*c};}
static I pw(I n,I q){ // n in [0,1/2], q>0: increasing in n, decreasing in q
  D lo=0,hi=0; if(n.a>0) lo=max(0.0,ex(dn(q.b*lg(n.a).a)).a);
  if(n.b>0){D l=lg(n.b).b; hi=min(1.0,ex(min(0.0,up(q.a*l))).b);} return {lo,hi};}
static I poly(const vector<D>&c,D t){I r=pt(0);for(int i=c.size()-1;i>=0;i--)r=r*pt(t)+pt(c[i]);return r;}
static I inc(const vector<D>&c,I t){return {poly(c,t.a).a,poly(c,t.b).b};} // nonneg coefficients
struct Box{D t0,t1,q0,q1,z0,z1;};
int main(int n,char**v){
  // ln2 = 2 atanh(1/3): sum 2/(k 3^k), tail < 1e-18 after k=35
  {I s=pt(1)/pt(3),s2=s*s,r=pt(0);for(int k=37;k>=1;k-=2)r=r*s2+pt(1)/pt(k);LN2=pt(2)*s*r+I{-1e-18,1e-18};}
  if(v[1][0]=='T'){ // self test against long double libm, points only
    D w=0;srand(1);for(int i=0;i<2000000;i++){D x=0.5*pow(rand()/(D)RAND_MAX,1+i%9),q=0.1477+0.8523*rand()/RAND_MAX;if(x<=0)continue;
      I r=pw(pt(x),pt(q));long double y=powl(x,q);if(!(r.a<=y&&y<=r.b)){printf("BAD %a %a\n",x,q);return 1;}w=max(w,(r.b-r.a)/(D)y);}
    printf("pow selftest ok, max rel width %.2e, ln2 width %.2e\n",w,LN2.b-LN2.a);return 0;}
  bool A=v[1][0]=='A',Z=v[2][0]=='z'; D pad=n>3?atof(v[3]):0; 
  vector<vector<D>> num,den,k;
  // coefficient polynomials
  vector<vector<D>> a=A?vector<vector<D>>{{1},{4,1},{6,4},{4,6},{1,4},{0,1}}:vector<vector<D>>{{1},{3,2},{3,6,1},{1,6,3},{0,2,3},{0,0,1}};
  k=A?vector<vector<D>>{{1},{3},{3},{1}}:vector<vector<D>>{{1},{2,1},{1,2},{0,1}};
  auto mul=[](vector<D>p,vector<D>q){vector<D>r(p.size()+q.size()-1,0.);for(size_t i=0;i<p.size();i++)for(size_t j=0;j<q.size();j++)r[i+j]+=p[i]*q[j];return r;};
  num.clear();for(int j=1;j<5;j++){auto x=mul(a[j-1],a[j+1]),y=mul(a[j],a[j]);while(x[0]==0&&y[0]==0){x.erase(x.begin());y.erase(y.begin());}num.push_back(x);den.push_back(y);}
  D q0=dn(0.1477),T0=(!A&&!Z)?dn(0.001):0;
  vector<Box> st={{T0,1,q0,1,0,Z?4.:.25}}; long tot=0,leaf=0; D mm=INF; int maxd=0; D mw=1; long cnt[3]={0,0,0};
  while(!st.empty()){Box B=st.back();st.pop_back();tot++; if(tot>60000000){puts("TOO MANY");return 1;}
    I t={B.t0,B.t1},q={B.q0,B.q1},z={B.z0,B.z1},R[4],K[4];
    for(int j=0;j<4;j++){I N=inc(num[j],t)/inc(den[j],t);N.a=max(N.a,0.);N.b=min(N.b,.5);R[j]=pw(N,q);K[j]=inc(k[j],t);}
    I one=pt(1),c[3][4]={{R[0]*R[1]*R[1],R[1],one,one},{R[1],one,one,R[2]},{one,one,R[2],R[3]*R[2]*R[2]}};
    I zp[4]={one,z,z*z,z*z*z}; D best=-INF;int bi=0;
    for(int i=0;i<3;i++){I e=pt(0);for(int j=0;j<4;j++){I T=K[j]*c[i][j]*zp[Z?j:3-j];e=(j&1)?e+T:e-T;}
      D m=max(e.a,-e.b);if(m>best)best=m,bi=i;}
    if(best>pad){leaf++;cnt[bi]++;mm=min(mm,best);continue;}
    D w[3]={B.t1-B.t0,B.q1-B.q0,(B.z1-B.z0)*(Z?1.5:4)};int x=max_element(w,w+3)-w;mw=min(mw,w[x]);
    if(w[x]<1e-7){printf("STUCK t %g q %g z %g\n",B.t0,B.q0,B.z0);return 1;}
    Box C=B; if(x==0){D m=(B.t0+B.t1)/2;B.t1=m;C.t0=m;}else if(x==1){D m=(B.q0+B.q1)/2;B.q1=m;C.q0=m;}else{D m=(B.z0+B.z1)/2;B.z1=m;C.z0=m;}
    st.push_back(B);st.push_back(C);}
  printf("%s %s pad %g PROVED boxes %ld leaves %ld (E0 %ld E1 %ld E2 %ld) min leaf margin %.3e min split width %.2e\n",v[1],v[2],pad,tot,leaf,cnt[0],cnt[1],cnt[2],mm,mw);
}
