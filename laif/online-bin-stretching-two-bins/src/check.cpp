// Independent checker / simulator. bv verify|sim|rules file P Q S seed secs w1 w2 ...
// All reals are integers: thirds etc. Loads are half-open intervals in 1/Q units.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std; typedef long long ll;
int P,Q,S,W,K,g; vector<int> w; unordered_map<string,array<unsigned char,32>> tab;
struct Pl{int c[2];int q;}; typedef vector<Pl> St;
struct Off{ set<int> A; int T=0; };                       // all floor-volumes of bin 1
Off offadd(const Off&o,int x){Off r;r.T=o.T+x;for(int k:o.A)for(int y:{k,k+x})if(y<=g&&r.T-y<=g)r.A.insert(y);return r;}
string enc(const Off&o,const St&s){unsigned m=0;for(int k:o.A)m|=1u<<k;string r((char*)&m,4);r+=(char)o.T;for(auto&p:s){r+=(char)p.c[0];r+=(char)p.c[1];r+=(char)p.q;}return r;}
int loq(int v){return v?Q*(v-1):0;} 
struct Cl{int C,rule,X;};
// rule 0: everything into Y. rule 1: fill X up to C; first misfit to Y, then the rest to X; X in [2P-C,C] -> rest to Y
Cl closeRule(int a,int b){Cl r{INT_MAX,0,0};int c[2]={a,b};for(int X=0;X<2;X++){int x=c[X],y=c[1-X];
  int A=max(Q*x,2*P-loq(x)); if(A<r.C)r={A,0,X};
  int B=max(max(Q*y+P,Q*x),(int)ceil((4.0*P-loq(y))/3-1e-9)); if(B<r.C)r={B,1,X};}return r;}
void canon(St&s,vector<int>*perm=nullptr,vector<int>*sw=nullptr){vector<int> id(K);iota(id.begin(),id.end(),0);
  if(sw)sw->assign(K,0);
  for(int i=0;i<K;i++)if(s[i].c[0]<s[i].c[1]){swap(s[i].c[0],s[i].c[1]);if(sw)(*sw)[i]=1;}
  stable_sort(id.begin(),id.end(),[&](int i,int j){ if(w[i]!=w[j])return i<j; return make_tuple(-s[i].c[0],-s[i].c[1],s[i].q)<make_tuple(-s[j].c[0],-s[j].c[1],s[j].q);});
  St t(K);for(int i=0;i<K;i++)t[i]=s[id[i]];map<int,int> m;for(auto&p:t){auto it=m.emplace(p.q,(int)m.size()).first;p.q=it->second;}s=t;if(perm)*perm=id;}
void load(const char*f){ifstream F(f,ios::binary);string raw((istreambuf_iterator<char>(F)),{});int H=5+3*K,R=H+32;assert(raw.size()%R==0);
  for(size_t i=0;i<raw.size();i+=R){array<unsigned char,32> v;memcpy(v.data(),&raw[i+H],32);bool n=tab.emplace(raw.substr(i,H),v).second;assert(n);}}
void verify(){ll tr=0,leaf=0,viol=0,mv=0,nul=0;int mxS=0,mxL=0;Off o0;o0.A={0};St r(K,Pl{{0,0},0});if(!tab.count(enc(o0,r))){puts("ROOT MISSING");viol++;}
 for(auto&kv:tab){const string&k=kv.first;unsigned m;memcpy(&m,k.data(),4);Off o;o.T=(unsigned char)k[4];for(int j=0;j<32;j++)if(m>>j&1)o.A.insert(j);
  St s(K);int cur=0;for(int i=0;i<K;i++){s[i]={{(unsigned char)k[5+3*i],(unsigned char)k[6+3*i]},(unsigned char)k[7+3*i]};cur+=w[i]*max(P,Q*max(s[i].c[0],s[i].c[1]));}
  mxS=max(mxS,cur);if(cur>S){viol++;}
  for(int i=0;i<K;i++)for(int j=0;j<i;j++)if(s[i].q==s[j].q&&(s[i].c[0]!=s[j].c[0]||s[i].c[1]!=s[j].c[1])){viol++;puts("group with unequal codes");}
  for(int x=0;x<=g;x++){Off d=offadd(o,x);if(d.A.empty())continue;int v=kv.second[x];if(v>=(1<<K)){viol++;puts("no move");continue;}mv++;
   // nature chooses, per distinct real bin (group,slot) hit and nonempty, whether fractional parts overflow
   map<pair<int,int>,int> bins;for(int i=0;i<K;i++){int f=v>>i&1;if(s[i].c[f])bins.emplace(make_pair(s[i].q,f),0);}
   int n=bins.size();for(int c=0;c<(1<<n);c++){int j=0;for(auto&b:bins)b.second=c>>j++&1;
    St t=s;int lo=0,hi=INT_MAX;for(int i=0;i<K;i++){int f=v>>i&1;int&z=t[i].c[f];z=z?z+x+bins[{s[i].q,f}]:x+1;t[i].q=2*s[i].q+f;
      lo=max(lo,loq(t[i].c[0])+loq(t[i].c[1]));hi=min(hi,Q*(t[i].c[0]+t[i].c[1]));}
    if(lo>=hi||lo>2*P)continue;tr++;canon(t);
    int e=0;for(int i=0;i<K;i++)e+=w[i]*closeRule(t[i].c[0],t[i].c[1]).C;
    if(e<=S){leaf++;mxL=max(mxL,e);continue;}
    string kk=enc(d,t);if(kk==k)nul++;if(!tab.count(kk)){viol++;if(viol<5)printf("not closed, not in table: value %d\n",e);}}}}
 printf("states %zu moves %lld transitions %lld nullmoves %lld closed-leaves %lld maxleaf %d maxstate %d S %d VIOLATIONS %lld\n",tab.size(),mv,tr,nul,leaf,mxL,mxS,S,viol);}
// brute-force adversary against each closing rule on a 1/(Q*F) grid, without offline constraint except total<=2P, item<=P
void rules(int F){int p=P*F,q=Q*F;ll chk=0,bad=0;int tight=INT_MAX;
 for(int a=0;a<=g+8;a++)for(int b=0;b<=a;b++)for(int X=0;X<2;X++)for(int ru=0;ru<2;ru++){int x=X?b:a,y=X?a:b;int C;
  if(ru==0)C=max(Q*x,2*P-loq(x));else{C=max(max(Q*y+P,Q*x),(int)ceil((4.0*P-loq(y))/3-1e-9));}C*=F;
  int x0=x?q*(x-1):0,x1=x?q*x-1:0,y0=y?q*(y-1):0,y1=y?q*y-1:0;int worst=0;
  for(int L=x0;L<=x1;L+=max(1,(x1-x0)/4))for(int M=y0;M<=y1;M+=max(1,(y1-y0)/4)){if(L+M>2*p)continue;
   if(ru==0){worst=max(worst,max(L,2*p-L));chk++;continue;}
   // phase 1: X any reachable level l in [L,C]; since increments arbitrary (>=1 grid) all levels reachable
   for(int l=L;l+M<=2*p&&l<=C;l++){chk++;worst=max(worst,max(l,M));if(l>=2*p-C){worst=max(worst,2*p-l);continue;}
     int rmin=C-l+1;for(int r=rmin;r<=p&&l+M+r<=2*p;r++){worst=max(worst,M+r);worst=max(worst,2*p-M-r);}}}
  if(worst>C){bad++;printf("rule bad a%d b%d X%d ru%d worst %d C %d\n",a,b,X,ru,worst,C);}tight=min(tight,C-worst);}
 printf("rules checked %lld bad %lld min slack %d (grid 1/%d)\n",chk,bad,tight,q);}
// exact simulator. bin = N, unit = N*Q/P
ll N,U; ll fails=0; int maxdepth=0; ll nulls=0,closedN=0;
double play(const vector<ll>&it){ // returns sum w_i max_i / (W N)
 vector<array<ll,2>> L(K,{0,0});vector<int> who(K);iota(who.begin(),who.end(),0); // slot i of the table state holds policy who[i]
 St s(K,Pl{{0,0},0});Off o;o.A={0};vector<Cl> cl(K);vector<int> mode(K);bool closed=false;
 auto code=[&](ll l){return l?(int)(l/U)+1:0;};
 for(ll r:it){if(!r)continue;
  if(closed){for(int i=0;i<K;i++){int X=cl[i].X;ll C=(ll)cl[i].C*(N/P);auto&l=L[i];
    if(mode[i]==0)l[1-X]+=r; else if(mode[i]==1){ if(l[X]>=2*N-C){mode[i]=0;l[1-X]+=r;} else if(l[X]+r<=C)l[X]+=r; else{l[1-X]+=r;mode[i]=2;} } else l[X]+=r;}
   continue;}
  int x=r/U;auto itb=tab.find(enc(o,s));if(itb==tab.end()){fails++;return 9;}
  int v=itb->second[x];if(v>=(1<<K)){fails++;return 9;}
  string old=itb->first;o=offadd(o,x);
  for(int i=0;i<K;i++){int f=v>>i&1;L[i][f]+=r;s[i].q=2*s[i].q+f;s[i].c[0]=code(L[i][0]);s[i].c[1]=code(L[i][1]);}
  vector<int> pe,sw;canon(s,&pe,&sw);auto L2=L;auto w2=who;for(int i=0;i<K;i++){auto l=L[pe[i]];if(sw[pe[i]])swap(l[0],l[1]);L2[i]=l;w2[i]=who[pe[i]];}L=L2;who=w2;
  if(enc(o,s)==old)nulls++;
  int e=0;for(int i=0;i<K;i++){cl[i]=closeRule(s[i].c[0],s[i].c[1]);e+=w[i]*cl[i].C;}
  if(e<=S){closed=true;closedN++;for(int i=0;i<K;i++)mode[i]=cl[i].rule;}
 }
 ll z=0;for(int i=0;i<K;i++)z+=w[i]*max(L[i][0],L[i][1]);return (double)z/W/N;}
mt19937_64 rg;
ll R(ll a){return a>0?rg()%a:0;}
struct Inst{vector<pair<ll,int>> it;}; // size, offline bin
void cutbin(Inst&I,int b){ll rem=N;int n;int m=R(6);static const int ns[]={1,2,2,3,3,4,5,8,20,60};n=ns[R(10)];
 for(int i=0;i<n&&rem>0;i++){ll z;if(i==n-1)z=rem;else if(m==0)z=N/n;else if(m==1)z=1+R(rem);else if(m==2){z=U*(1+R(27))+R(5)-2;}else if(m==3)z=1+R(2*N/n);else if(m==4){z=U*R(14)+(R(2)?U-1-R(3):R(3));}else z=1+R(U);
  z=max(1LL,min(z,rem));I.it.push_back({z,b});rem-=z;} if(rem>0&&R(4))I.it.push_back({rem,b});}
double val(const Inst&I){vector<ll> v;for(auto&p:I.it)v.push_back(p.first);return play(v);}
void fix(Inst&I){ll s[2]={0,0};vector<pair<ll,int>> o;for(auto p:I.it){if(p.first<=0)continue;p.first=min(p.first,N-s[p.second]);if(p.first<=0)continue;s[p.second]+=p.first;o.push_back(p);}I.it=o;}
void sim(double secs,ll seed){rg.seed(seed);N=(ll)P*3000;U=N*Q/P; auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 ll plays=0,over=0;double best=0;Inst B;double lim=(double)S/W/P;
 while(el()<secs){Inst I;cutbin(I,0);cutbin(I,1);shuffle(I.it.begin(),I.it.end(),rg);if(!R(3))sort(I.it.begin(),I.it.end());double c=val(I);plays++;int stale=0;
  while(stale<1500){Inst J=I;int n=J.it.size();if(!n)break;int k=1+R(2);while(k--){n=J.it.size();if(!n)break;int i=R(n),j=R(n);switch(R(9)){
     case 0:swap(J.it[i],J.it[j]);break;
     case 1:{auto p=J.it[i];J.it.erase(J.it.begin()+i);J.it.insert(J.it.begin()+R(n),p);break;}
     case 2:{ll z=J.it[i].first;if(z<2)break;ll a=1+R(z-1);if(!R(2))a=max(1LL,min(z-1,a/U*U+(ll)R(3)-1));int b=J.it[i].second;J.it[i].first=a;J.it.insert(J.it.begin()+R(n+1),{z-a,b});break;}
     case 3:J.it[i].first+=R(2*U)-U;break;
     case 4:J.it[i].first=J.it[i].first/U*U+(R(2)?U-1:0);break;
     case 5:if(i!=j&&J.it[i].second==J.it[j].second){ll d=R(U);d=min(d,J.it[j].first-1);J.it[i].first+=d;J.it[j].first-=d;}break;
     case 6:if(i!=j&&J.it[i].second==J.it[j].second){J.it[i].first+=J.it[j].first;J.it.erase(J.it.begin()+j);}break;
     case 7:J.it.insert(J.it.begin()+R(n+1),{1+R(R(2)?10:N/2),(int)R(2)});break;
     case 8:J.it[i].first+=(ll)R(7)-3;break;}}
   fix(J);double d=val(J);plays++;if(d>lim+1e-12){over++;}
   if(d>=c){if(d>c)stale=0;else stale++;c=d;I=J;}else stale++;
   if(d>best){best=d;B=J;}
   if((plays&255)==0&&el()>secs)break;}}
 printf("plays %lld closed %lld nullmoves %lld lookup-fails %lld over-bound %lld worst %.6f bound %.6f\n worst instance (size/bin, offline bin):",plays,closedN,nulls,fails,over,best,lim);for(auto&p:B.it)printf(" %.6f/%d",(double)p.first/N,p.second);puts("");}
int main(int c,char**a){string m=a[1];P=atoi(a[3]);Q=atoi(a[4]);S=atoi(a[5]);g=P/Q;for(int i=8;i<c;i++){w.push_back(atoi(a[i]));W+=w.back();}K=w.size();
 if(m=="rules"){rules(atoi(a[6]));return 0;}load(a[2]);if(m=="verify")verify();else sim(atof(a[7]),atoll(a[6]));}
