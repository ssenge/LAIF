// Iterated coverage instance: groups 1..q, sizes s, values v; f_i = f_{i-1} + x_i/s_i (v_i - f_{i-1}).
// Best ordering that visits the groups in increasing order (partial groups allowed) by dynamic programming; hill climbing over (s,v).
// usage: chain q maxN seconds seed
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; mt19937_64 rg; double U(){return uniform_real_distribution<>(0,1)(rg);} double G(){return normal_distribution<>()(rg);}
struct I{vector<int>s;V v;};
V optf(const I&a){int N=a.s.back();V O(N+1,-1);O[0]=0;for(size_t i=0;i<a.s.size();i++){V P=O;for(int t=0;t<=N;t++)if(O[t]>=0)for(int x=1;x<=a.s[i]&&t+x<=N;x++)P[t+x]=max(P[t+x],O[t]+(a.v[i]-O[t])*x/a.s[i]);O=P;}
 for(int t=1;t<=N;t++)O[t]=max(O[t],O[t-1]);return O;}
bool ok(const I&a,const V&O,double r){int N=a.s.back();V W(N+1,-1);W[0]=0;for(size_t i=0;i<a.s.size();i++){V P=W;for(int t=0;t<=N;t++)if(W[t]>=0)for(int x=1;x<=a.s[i]&&t+x<=N;x++){double y=W[t]+(a.v[i]-W[t])*x/a.s[i];if(y*r<O[t+x])break;P[t+x]=max(P[t+x],y);}W=P;}
 return W[N]>=0;}
double val(const I&a){V O=optf(a);double l=1,h=2;for(int k=0;k<40;k++){double m=(l+h)/2;(ok(a,O,m)?h:l)=m;}return h;}
int main(int c,char**w){int q=atoi(w[1]),N=atoi(w[2]);double T=atof(w[3]);rg.seed(atoi(w[4])*1000003+q*101+N);auto t0=clock();auto el=[&]{return double(clock()-t0)/CLOCKS_PER_SEC;};
 I t;t.s={2,5};t.v={.5,1};assert(fabs(val(t)-1.25)<1e-9);
 double B=0;I b;while(el()<T){I a;a.s.resize(q);a.v.resize(q);double x=N*(0.4+0.6*U()),y=1;
   for(int i=q-1;i>=0;i--){a.s[i]=max(1,int(x+.5));a.v[i]=y;x*=0.15+0.5*U();y*=0.35+0.45*U();}
   double r=val(a);double sg=.1;double last=el();int fail=0;
   while(el()<T&&fail<6000){I d=a;if(U()<.35){int i=rg()%q;int m=max(1,int(d.s[i]*sg));d.s[i]+=int(rg()%(2*m+1))-m;if(d.s[i]<1||d.s[q-1]>N){fail++;continue;}bool g=1;for(int j=1;j<q;j++)g&=d.s[j]>d.s[j-1];if(!g){fail++;continue;}}
     for(int i=0;i<q-1;i++)if(U()<.6)d.v[i]*=exp(sg*G()*pow(10,-3*U()));bool g=1;for(int j=1;j<q;j++)g&=d.v[j]>=d.v[j-1];
     if(!g){fail++;continue;} V O=optf(d);if(ok(d,O,r+1e-7)){fail++;if(fail%500==0)sg=max(1e-4,sg*.7);continue;}
     r=val(d);a=d;fail=0;}
   if(r>B+1e-6){B=r;b=a;printf("%d %d %.6f s",q,N,B);for(int s:b.s)printf(" %d",s);printf(" v");for(double z:b.v)printf(" %.6f",z);printf(" t%.0f\n",el());fflush(stdout);}}
}
