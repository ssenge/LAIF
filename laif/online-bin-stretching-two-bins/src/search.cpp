// Randomized online bin stretching, m=2, all real inputs. Mixture of K deterministic policies, integer weights w.
// Unit = 1/G of a bin, G=P/Q. Item class x = floor(size), 0..g=floor(G). Bin code v: 0 = truly empty, v>=1: load in [v-1,v).
// Policies with identical history share a group id: identical real loads, hence identical carries.
// WIN => E[max load] <= S/(W P) for every input that fits offline into 2 unit bins.
// usage: kp5 P/Q S w1 w2 ... [dump file via env DUMP]
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std; typedef unsigned __int128 u128; typedef unsigned long long u64;
int P,Q,g,K,S,W,w[6]; u64 nodes; clock_t T0; double LIM=54e6;
struct Pol{int a,b,q;}; struct St{Pol p[5];}; struct MS{u64 m;int T;};
struct TO{};
static inline int lo(int v){return v?v-1:0;}
struct Tab{ vector<u128> k; size_t n; Tab():k(1<<20),n(0){}
  static size_t h(u128 x){u64 a=(u64)x*0x9E3779B97F4A7C15ull^(u64)(x>>64)*0xC2B2AE3D27D4EB4Full;a^=a>>29;a*=0xBF58476D1CE4E5B9ull;return a^a>>32;}
  int get(u128 x){size_t m=k.size()-1;for(size_t i=h(x)&m;;i=(i+1)&m){if(!k[i])return -1;if(k[i]>>1==x)return (int)(k[i]&1);}}
  void ins(u128 y){size_t m=k.size()-1,i=h(y>>1)&m;while(k[i])i=(i+1)&m;k[i]=y;}
  void put(u128 x,int v){if(n*10>k.size()*7){if(k.size()>=(1u<<28))throw TO();vector<u128>o(k.size()*2);o.swap(k);for(u128 y:o)if(y)ins(y);}ins(x<<1|v);n++;} } memo;
MS add(MS c,int x){ if(!x)return c; c.m|=c.m<<x; c.m&=(2ull<<g)-1; c.T+=x; if(c.T>g)c.m&=~((1ull<<(c.T-g))-1); return c;}
int smax(MS c){return c.m?g-(c.T-(63-__builtin_clzll(c.m))):-1;}
int settle(int A,int B){ int c=1<<30; for(int k=0;k<2;k++){ int X=k?B:A,Y=k?A:B;
    c=min(c,max(Q*X,2*P-Q*lo(X)));                                  // rest into Y
    c=min(c,max({(4*P-Q*lo(Y)+2)/3,Q*Y+P,Q*X})); } return c; }      // fill X to [2G-C,C], first overshooting item to Y
void canon(St&s){ for(int i=0;i<K;i++)if(s.p[i].a<s.p[i].b)swap(s.p[i].a,s.p[i].b);
  auto gt=[](const Pol&x,const Pol&y){return x.a!=y.a?x.a>y.a:x.b!=y.b?x.b>y.b:x.q<y.q;};
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)if(w[i]==w[j]&&gt(s.p[j],s.p[i]))swap(s.p[i],s.p[j]);
  int r[32];for(int&x:r)x=-1;int n=0;for(int i=0;i<K;i++){int&z=r[s.p[i].q];if(z<0)z=n++;s.p[i].q=z;} }
bool cons(const St&s){int mx=0,mn=1<<30;for(int i=0;i<K;i++){mx=max(mx,lo(s.p[i].a)+lo(s.p[i].b));mn=min(mn,s.p[i].a+s.p[i].b);}return mx*Q<=2*P&&mx<mn;}
bool win(MS c,const St&s);
u128 key(MS c,const St&s){u128 k=c.m;k=k<<7|(c.T+1);for(int i=0;i<K;i++)k=k<<15|(s.p[i].a<<9|s.p[i].b<<3|s.p[i].q);return k;}
vector<St>*rec=nullptr;
bool carries(MS d,const St&s,int x,int v){
  int cid[16];for(int&z:cid)z=-1;int nc=0;int bit[5];St b=s;
  for(int i=0;i<K;i++){int f=v>>i&1;int q=s.p[i].q*2+f;b.p[i].q=q;int load=f?s.p[i].b:s.p[i].a;
    if(!load)bit[i]=-1;else{if(cid[q]<0)cid[q]=nc++;bit[i]=cid[q];}
    (f?b.p[i].b:b.p[i].a)=load?load+x:x+1;}
  for(int m=(1<<nc)-1;m>=0;m--){St t=b;for(int i=0;i<K;i++)if(bit[i]>=0&&(m>>bit[i]&1))((v>>i&1)?t.p[i].b:t.p[i].a)++;
    if(!cons(t))continue;
    canon(t);if(x==0){bool same=true;for(int i=0;i<K;i++)if(t.p[i].a!=s.p[i].a||t.p[i].b!=s.p[i].b||t.p[i].q!=s.p[i].q)same=false;if(same)continue;} // null move: same state
    auto*rs=rec;rec=nullptr;bool wt=win(d,t);rec=rs;if(!wt)return false;if(rec)rec->push_back(t);}
  return true;}
bool win(MS c,const St&s){
  int se=0,l=0,sm=smax(c);for(int i=0;i<K;i++){auto&p=s.p[i];se+=w[i]*settle(p.a,p.b);l+=w[i]*max({P,Q*p.a,Q*(lo(p.b)+sm+1)});}
  if(se<=S)return true;if(l>S)return false;
  u128 k=key(c,s);int it=memo.get(k);if(it>=0)return it;
  if((++nodes&1023)==0&&clock()-T0>LIM)throw TO();
  bool ok=true;
  for(int x=sm;x>=0&&ok;x--){MS d=add(c,x);pair<int,int>o[32];int no=0;
    for(int v=0;v<(1<<K);v++){bool dup=false;for(int i=0;i<K;i++){if(!s.p[i].a&&(v>>i&1))dup=true;
        for(int j=i+1;j<K;j++)if(w[i]==w[j]&&s.p[i].q==s.p[j].q&&(v>>i&1)>(v>>j&1))dup=true;}
      if(dup)continue;int h=0;for(int i=0;i<K;i++){int a=s.p[i].a,b=s.p[i].b;int&z=(v>>i&1)?b:a;z=z?z+x:x+1;h+=w[i]*settle(a,b);}o[no++]={h,v};}
    sort(o,o+no);bool f=false;for(int i=0;i<no&&!f;i++)f=carries(d,s,x,o[i].second);
    if(!f)ok=false;}
  memo.put(k,ok);return ok;}
#include <cstring>
Tab seen; FILE*F; u64 cnt=0;
void dump(MS c,const St&s0){ vector<pair<MS,St>> st{{c,s0}};
  while(!st.empty()){auto[c,s]=st.back();st.pop_back();int se=0;for(int i=0;i<K;i++)se+=w[i]*settle(s.p[i].a,s.p[i].b);if(se<=S)continue;
    u128 k=key(c,s);if(seen.get(k)>=0)continue;seen.put(k,1);cnt++;
    unsigned char r[64];int n=0;u64 m=c.m;memcpy(r,&m,4);n=4;r[n++]=c.T;for(int i=0;i<K;i++){r[n++]=s.p[i].a;r[n++]=s.p[i].b;r[n++]=s.p[i].q;}
    int sm=smax(c);fwrite(r,1,n,F);unsigned char vs[32];for(auto&z:vs)z=255;
    for(int x=0;x<=sm;x++){MS d=add(c,x);bool f=false;
      for(int v=0;v<(1<<K)&&!f;v++){vector<St> ch;rec=&ch;bool ok=carries(d,s,x,v);rec=nullptr;if(ok){f=true;vs[x]=v;for(auto&t:ch)st.push_back({d,t});}}
      if(!f){puts("DUMP FAIL");exit(1);}}
    fwrite(vs,1,32,F);} }
int main(int n,char**a){sscanf(a[1],"%d/%d",&P,&Q);g=P/Q;int S0=atoi(a[2]);K=n-3;if(g>30||K>5)return 1;for(int i=0;i<K;i++)W+=w[i]=atoi(a[3+i]);
  for(S=S0?S0:W*P*23/20;;S++){memo=Tab();nodes=0;T0=clock();St s;for(int i=0;i<K;i++)s.p[i]={0,0,0};int r;try{r=win(MS{1,0},s);}catch(TO&){r=-1;}
    if(r==1&&getenv("DUMP")){LIM=1e18;F=fopen(getenv("DUMP"),"wb");St z;for(int i=0;i<K;i++)z.p[i]={0,0,0};dump(MS{1,0},z);fclose(F);printf("dumped %llu states\n",cnt);}
    if(r||S0){printf("G=%d/%d w=",P,Q);for(int i=0;i<K;i++)printf("%d,",w[i]);printf(" S=%d ratio=%.5f %s nodes=%llu t=%.1f\n",S,(double)S/W/P,r==1?"WIN":r?"LIMIT":"LOSE",nodes,(clock()-T0)/1e6);fflush(stdout);break;}}
}
