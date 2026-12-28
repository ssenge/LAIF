// Rigorous proof of (C): R(s)=int_0^s r e^{-r f(r m)} Q(r;g,G) dr >= 0 for all s>=0 and (g,G) in [0,1]^2, m=max(g,G)^2.
// Cells of (g,G) by bisection. On a cell m is replaced by its lower value (allowed by the proof), so the weights are numbers.
#include "ivl.h"
#include <map>
#include <ctime>
using namespace std;
int main(int n,char**v){
  int N0=n>1?atoi(v[1]):64;double h=n>2?atof(v[2]):1./512;
  P f=thef();if(n>3)f[3]=I(atof(v[3]));P f1=der(f),f2=der(f1),F=f;I a=f2[0];F[1]=F[1]+I(.5);
  P b(15,I(0));for(int i=0;i<8;i++)for(int j=0;j<8;j++)b[i+j]=b[i+j]+F[i]*F[j];
  for(int i=0;i<7;i++)b[i]=b[i]-I(2)*f1[i];b[1]=b[1]-a;
  // b[0]=1-1=0 exactly; b(t)/t = bp(t)-bn(t), bp and bn with coefficients >=0
  P bp,bn;for(int i=1;i<15;i++){bp.push_back(I(max(b[i].a,0.)));bn.push_back(I(max(-b[i].a,0.)));} // lower ends: b_i >= bp_i-bn_i
  vector<double> s;for(double x=0;x<8;x+=h)s.push_back(x);while(s.back()<64)s.push_back(s.back()*1.0078125);
  double S=s.back();int m=s.size()-1;
  // tail s>S: Q >= -f''(s)-bn(s) (all other terms >=0), weight <= s e^{-s}; s^k e^{-s/2} decreases for s>2k, k<=15, S>30
  I tail=I(2)*I(S)*(ev(f2,I(S))+ev(bn,I(S)))*expm(I(S));
  map<double,vector<I>> W;
  auto wt=[&](double M0)->vector<I>&{auto&w=W[M0];if(w.empty()){vector<I> e;I M=I(M0)*I(M0);
      for(double x:s)e.push_back(expm(I(x)*ev(f,I(x)*M)));
      for(int i=0;i<m;i++){I d=(I(s[i+1])*I(s[i+1])-I(s[i])*I(s[i]))/I(2);w.push_back(I(max(dn(e[i+1].a*d.a),0.),up(e[i].b*d.b)));}}return w;};
  struct C{double g0,g1,G0,G1;};vector<C> st;
  for(int i=0;i<N0;i++)for(int j=0;j<N0;j++)st.push_back({i/(double)N0,(i+1)/(double)N0,j/(double)N0,(j+1)/(double)N0});
  long cells=0,good=0;double small=1,rinf=1e9,rmin=1e9,area=0;C wc{};
  while(!st.empty()){
    if(clock()/(double)CLOCKS_PER_SEC>54){printf("TIME cells %ld left %zu smallest %g\n",cells,st.size(),small);return 1;}
    C c=st.back();st.pop_back();cells++;
    double D=max({0.,c.G0-c.g1,c.g0-c.G1});vector<I>&w=wt(max(c.g0,c.G0));   // cell corners are dyadic: differences exact
    double R=0,lowR=1e9;bool ok=true;I one_D=I(1)-I(D);
    for(int i=0;i<m;i++){
      I tl(dn(s[i]*c.g0)),tr(up(s[i+1]*c.g1)),ul(dn(s[i]*c.G0)),ur(up(s[i+1]*c.G1));
      if(tl.a<0)tl=I(0);if(ul.a<0)ul=I(0);
      I sl=I(max((ev(f1,ul)-I(.5)).a,0.));
      double q=(a-one_D*ev(f2,ur)+(I(2)*ev(f,tl)+tl)*sl+ev(bp,tl)-ev(bn,tr)).a;
      R=dn(R+dn(q*(q>0?w[i].a:w[i].b)));           // the lower bound of R is monotone inside the step
      if(q<0)lowR=min(lowR,R);if(R<0){ok=false;break;}
    }
    if(ok&&dn(R-tail.b)<=0)ok=false;
    if(ok){good++;area+=(c.g1-c.g0)*(c.G1-c.G0);rinf=min(rinf,R);if(lowR<rmin){rmin=lowR;wc=c;}small=min(small,c.g1-c.g0);continue;}
    if(c.g1-c.g0<1e-4){printf("FAIL g %.6f G %.6f left %zu\n",c.g0,c.G0,st.size());return 1;}
    double p=(c.g0+c.g1)/2,q=(c.G0+c.G1)/2;st.push_back({c.g0,p,c.G0,q});st.push_back({p,c.g1,c.G0,q});st.push_back({c.g0,p,q,c.G1});st.push_back({p,c.g1,q,c.G1});
  }
  printf("CERTIFIED (C): cells %ld accepted %ld area %.17g smallest width %g steps %d S %g tail<=%.3g min R(S) %.6g min partial %.3g at g %.5f G %.5f time %.1f\n",
    cells,good,area,small,m,S,tail.b,rinf,rmin,wc.g0,wc.G0,clock()/(double)CLOCKS_PER_SEC);
}
