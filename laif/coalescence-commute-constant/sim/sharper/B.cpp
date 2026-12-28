// Rigorous part of Lemma 10 on [0,2] and the value of rho_1. Interval arithmetic from ivl.h.
#include "ivl.h"
#include <ctime>
using namespace std;
const int K[21]={9147,13013,14506,14903,14928,14919,14887,14795,14602,14284,13839,13305,12710,12097,11490,10904,10351,9833,9353,8909,8500}; // 10^4 B(j/10)
int main(){
  P f=thef(),f1=der(f),f2=der(f1),f3=der(f2),X,Y;for(int i=0;i<8;i++)X.push_back(f[i]*I(i+1));
  for(auto x:f1)Y.push_back(I(2)*x);Y[0]=I(0);  // 2f'(0)-1=0 exactly
  // divided difference (p(s)-p(u))/(s-u)=sum_i p_i sum_{j<i} s^j u^{i-1-j}, nondecreasing in s,u>=0 as p_i>=0
  auto dd=[](const P&p,I s,I u){I r(0),h(1),pu(1);for(size_t i=1;i<p.size();i++){r=r+p[i]*h;pu=pu*u;h=h*s+pu;}return r;};
  struct C{int k;I s;I u;};
  long cells=0,cellsA=0;double mD=1e9,mA=1e9;
  for(int k=0;k<20;k++){
    I b0=I(K[k])/I(10000),b1=I(K[k+1])/I(10000),sl=(b1-b0)*I(10);
    auto B=[&](double t){return b0+(b1-b0)*I(t);};           // s=(k+t)/10, t in [0,1] dyadic
    auto S=[&](double t){return (I(k)+I(t))/I(10);};
    struct Z{double t0,t1,v0,v1;};vector<Z> st;               // u=2v, v in [0,1]
    for(int i=0;i<16;i++)st.push_back({0,1,i/16.,(i+1)/16.});
    while(!st.empty()){Z z=st.back();st.pop_back();if(2*z.v0>S(z.t1).b)continue;cells++;
      double bm=min(B(z.t0).a,B(z.t1).a);
      double d=(I(bm)*dd(X,I(max(S(z.t0).a,0.)),I(2*z.v0))-dd(Y,I(S(z.t1).b),I(2*z.v1))).a;
      if(d>0){mD=min(mD,d);continue;}
      if(z.v1-z.v0<1e-7){printf("FAIL slope k %d t %g u %g\n",k,z.t0,2*z.v0);return 1;}
      double p=(z.t0+z.t1)/2,q=(z.v0+z.v1)/2;
      if((z.t1-z.t0)/10>2*(z.v1-z.v0)){st.push_back({z.t0,p,z.v0,z.v1});st.push_back({p,z.t1,z.v0,z.v1});}
      else{st.push_back({z.t0,z.t1,z.v0,q});st.push_back({z.t0,z.t1,q,z.v1});}}
    vector<pair<double,double>> a{{0,1}};
    while(!a.empty()){auto [l,r]=a.back();a.pop_back();cellsA++;
      double d=(I(2)+ev(Y,I(max(S(l).a,0.)))-I(max(B(l).b,B(r).b))*ev(X,I(S(r).b))+sl).a;
      if(d>0){mA=min(mA,d);continue;}
      if(r-l<1e-7){printf("FAIL A+B' k %d t %g\n",k,l);return 1;}a.push_back({l,(l+r)/2});a.push_back({(l+r)/2,r});}
  }
  printf("CERTIFIED slopes: B(s)>=(Y(s)-Y(u))/(X(s)-X(u)) for 0<=u<s<=2, cells %ld, smallest bound %.3g\n",cells,mD);
  printf("CERTIFIED A+B'>0 on [0,2], cells %ld, smallest bound %.3g\n",cellsA,mA);
  // rho_1: midpoint rule on [0,4], (Ew)''=E(w(X^2-X')-2Xw'+w''), tail s>=4: 1+2f'<=f+sf'=J', so tail<=e^{-4f(4)}
  const int N=1<<20;I h=I(4)/I(N),tot(0),err(0);P X1=der(X);
  for(int i=0;i<N;i++){I m((i+.5)*4/N),s(i*4./N,(i+1)*4./N);          // dyadic, exact
    tot=tot+expm(m*ev(f,m))*(I(1)+I(2)*ev(f1,m));
    I E=expm(s*ev(f,s)),p=ev(X,s),w=I(1)+I(2)*ev(f1,s);err=err+E*(w*(p*p-ev(X1,s))-I(2)*p*I(2)*ev(f2,s)+I(2)*ev(f3,s));}
  I r=tot*h+err*h*h*h/I(24)+I(0,expm(I(4)*ev(f,I(4))).b),q=I(1)/r;
  printf("rho_1 in [%.15f, %.15f]\n1/rho_1 in [%.15f, %.15f]\n1/rho_1<0.5858: %d  time %.1f\n",r.a,r.b,q.a,q.b,q.b<dn(0.5858),clock()/(double)CLOCKS_PER_SEC);
}
