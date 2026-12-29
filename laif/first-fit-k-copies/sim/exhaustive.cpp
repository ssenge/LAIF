// exhaustive search over all lists with n items: families of feasible sets with a 2-summability check; args: n k shard nshards
// 2-summability violation (upper bound set U); realised by integer sizes <=W (lower bound set R). R==U => complete, no quoted count.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <functional>
#include <numeric>
using namespace std; typedef unsigned __int128 K; const K one=1;
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]),sh=atoi(v[3]),ns=atoi(v[4]),N=1<<n;
 vector<int> o(N);iota(o.begin(),o.end(),0);auto rk=[&](int m){int s=0;for(int i=0;i<n;i++)if(m>>i&1)s+=i+1;return s;};
 stable_sort(o.begin(),o.end(),[&](int a,int b){return rk(a)<rk(b);});
 vector<vector<int>> pr(N);for(int m=0;m<N;m++)for(int i=0;i<n;i++)if(m>>i&1){if(i==0)pr[m].push_back(m^1);else if(!(m>>(i-1)&1))pr[m].push_back(m^(3<<(i-1)));}
 vector<K> all;function<void(int,K)> go=[&](int p,K f){if(p==N){if(f>>(1<<(n-1))&1)all.push_back(f);return;}
   int m=o[p];bool ok=true;for(int q:pr[m])if(!(f>>q&1))ok=false;if(ok)go(p+1,f|one<<m);if(m)go(p+1,f);};go(0,0);
 vector<int> t(N,0);for(int m=0;m<N;m++){int w=1;for(int i=0;i<n;i++,w*=3)if(m>>i&1)t[m]+=w;}
 set<K> U;int p3=1;for(int i=0;i<n;i++)p3*=3;vector<int> mk(p3,-1);int id=0;
 for(K f:all){bool bad=false;for(int a=0;a<N;a++)if(f>>a&1)for(int b=a;b<N;b++)if(f>>b&1)mk[t[a]+t[b]]=id;
   for(int a=0;a<N&&!bad;a++)if(!(f>>a&1))for(int b=a;b<N;b++)if(!(f>>b&1)&&mk[t[a]+t[b]]==id){bad=true;break;}
   if(!bad)U.insert(f);id++;}
 map<K,vector<int>> R;int W=0;vector<int> s(n),sm(N,0),ix(N);
 while(R.size()<U.size()&&W<25){W++;s[n-1]=W;function<void(int,int)> rec=[&](int i,int lo){if(i<n-1){for(int x=lo;x<=W;x++){s[i]=x;rec(i+1,x);}return;}
   for(int m=1;m<N;m++){int l=__builtin_ctz(m);sm[m]=sm[m&(m-1)]+s[l];}iota(ix.begin(),ix.end(),0);sort(ix.begin(),ix.end(),[&](int a,int b){return sm[a]<sm[b];});
   K f=0;for(int p=0;p<N;p++){f|=one<<ix[p];if((p==N-1||sm[ix[p+1]]>sm[ix[p]])&&sm[ix[p]]>=W&&!R.count(f)){auto q=s;q.push_back(sm[ix[p]]);R[f]=q;}}};rec(0,1);}
 for(auto&e:R)if(!U.count(e.first)){puts("R not in U!?");return 1;}
 if(!sh)printf("n=%d regular %zu 2-asummable %zu realised %zu maxsize %d complete %d\n",n,all.size(),U.size(),R.size(),W,R.size()==U.size());
 if(ns==0)return 0;
 int b=k+1,T=1;for(int i=0;i<n;i++)T*=b;vector<int> pw(n,1);for(int i=1;i<n;i++)pw[i]=pw[i-1]*b;
 int bf=0,bo=1;vector<int> bs,bp;int cnt=0;
 for(auto&e:R){if(cnt++%ns!=sh)continue;vector<char> ok(N);for(int m=0;m<N;m++)ok[m]=e.first>>m&1;
  // max over orders of FF
  vector<int> p(n),bestp;iota(p.begin(),p.end(),0);int F=0;do{int bin[40],B=0;for(int r=0;r<k;r++)for(int y=0;y<n;y++){int q=1<<p[y],j=0;for(;j<B;j++)if(!(bin[j]&q)&&ok[bin[j]|q])break;if(j==B)bin[B++]=0;bin[j]|=q;}if(B>F){F=B;bestp=p;}}while(next_permutation(p.begin(),p.end()));
  // OPT: breadth-first by number of bins over residual vectors; each bin = any feasible set taken from items with residual>0, containing the lowest such item
  vector<char> seen(T,0);vector<int> cur{T-1};int O=0;while(true){bool done=false;vector<int> nx;O++;for(int st:cur){int av=0,lo=-1;for(int i=n-1;i>=0;i--)if(st/pw[i]%b){av|=1<<i;if(lo<0)lo=i;}
     for(int m=av;m;m=(m-1)&av)if((m>>lo&1)&&ok[m]){bool mx=true;for(int i=0;i<n;i++)if((av>>i&1)&&!(m>>i&1)&&ok[m|1<<i])mx=false;if(!mx)continue;int q=st;for(int i=0;i<n;i++)if(m>>i&1)q-=pw[i];if(!q)done=true;if(!seen[q]){seen[q]=1;nx.push_back(q);}}}
   if(done)break;cur.swap(nx);}
  if(F*bo>bf*O){bf=F;bo=O;bs=e.second;bp=bestp;}}
 printf("n=%d k=%d shard %d/%d max %d/%d=%.5f S=%d D=",n,k,sh,ns,bf,bo,(double)bf/bo,bs[n]);for(int i:bp)printf("%d ",bs[i]);puts("");}
