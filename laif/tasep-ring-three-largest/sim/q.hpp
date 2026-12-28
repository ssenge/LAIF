// exact [w] by recursion (2.1); words mod rotation with letter 1 at site 0; polynomials = sorted (packed exponents, coeff)
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <unordered_map>
#include <vector>
#include <map>
#include <cmath>
using namespace std; typedef unsigned long long U; typedef __int128 I;
typedef vector<pair<U,long long>> P; typedef array<signed char,10> Wd; // 0 = empty
extern int n;
inline U var(int a){return 1ULL<<(6*(a-1));}   // exponent of t_a, 6 bits (degree<=36 for n=9)
inline Wd canon(const Wd&w){int s=0;while(w[s]!=1)s++;Wd r{};for(int i=0;i<n;i++)r[i]=w[(s+i)%n];return r;}
inline U key(const Wd&w){U k=0;for(int i=0;i<n;i++)k=k*11+w[i];return k;}
inline void norm(P&a){sort(a.begin(),a.end());size_t j=0;for(size_t i=0;i<a.size();){U k=a[i].first;long long c=0;for(;i<a.size()&&a[i].first==k;i++)if(__builtin_add_overflow(c,a[i].second,&c))abort();if(c)a[j++]={k,c};}a.resize(j);}
inline void add(P&a,const P&b,U sh,long long c=1){for(auto&x:b)a.push_back({x.first+sh,c*x.second});}
struct Lv{vector<Wd> w;unordered_map<U,int> id;vector<P> v;const P&operator()(const Wd&x)const{return v[id.at(key(canon(x)))];}};
inline bool walk(const Wd&u,int S,int m,Wd&w,U&wt){int fr=S;w=Wd{};int vis[10]={0};for(int a=1;a<m;a++){int s=0;while(u[s]!=a)s++;while(!(fr>>s&1)){if(!(S>>s&1)&&!vis[s])vis[s]=a;s=(s+1)%n;}w[s]=a;fr^=1<<s;}
  w[__builtin_ctz(fr)]=m;wt=0;for(int i=0;i<n;i++)if(!(S>>i&1))wt+=var(vis[i]?vis[i]:m);return true;}
inline Lv words(int m){Lv L;Wd w{};w[0]=1;function<void(int)>go=[&](int a){if(a>m){L.id[key(w)]=L.w.size();L.w.push_back(w);return;}for(int i=1;i<n;i++)if(!w[i]){w[i]=a;go(a+1);w[i]=0;}};go(2);L.v.resize(L.w.size());return L;}
inline vector<Lv> build(int M){vector<Lv> A(M+1);A[1]=words(1);A[1].v[0]={{var(1)*(n-1),1}};
 for(int m=2;m<=M;m++){A[m]=words(m);vector<vector<pair<int,U>>> pre(A[m].w.size());for(size_t i=0;i<A[m-1].w.size();i++)for(int S=0;S<1<<n;S++)if(__builtin_popcount(S)==m){Wd w;U wt;walk(A[m-1].w[i],S,m,w,wt);pre[A[m].id[key(canon(w))]].push_back({(int)i,wt});}
  for(size_t j=0;j<pre.size();j++){P&p=A[m].v[j];size_t lim=1<<20;for(auto&x:pre[j]){add(p,A[m-1].v[x.first],x.second);if(p.size()>lim){norm(p);lim=max(lim,2*p.size());}}norm(p);p.shrink_to_fit();}
 }return A;}
// T_e(z): letters move from u to z visiting only e
inline P T(const Lv&L,const Wd&z,int e){vector<int> rec;int mx=0;for(int s=(e+1)%n;z[s];s=(s+1)%n)if(z[s]>mx){mx=z[s];rec.push_back(s);}
 P r;for(int R=1;R<1<<rec.size();R++){Wd u=z;int h=e,mn=0;for(size_t i=0;i<rec.size();i++)if(R>>i&1){u[h]=z[rec[i]];if(!mn)mn=u[h];h=rec[i];u[h]=0;}add(r,L(u),var(mn));}norm(r);return r;}
inline P sub(const P&a,const P&b){P r=a;add(r,b,0,-1);norm(r);return r;}
inline int neg(const P&a){int c=0;for(auto&x:a)c+=x.second<0;return c;}
inline string str(const Wd&w){string s;for(int i=0;i<n;i++)s+=w[i]?char('0'+w[i]):'E';return s;}
inline string mon(U k){string s;for(int a=1;a<n;a++){int e=k>>(6*(a-1))&63;if(e)s+="t"+to_string(a)+"^"+to_string(e)+" ";}return s;}
