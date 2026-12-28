// Exact value of the discretised kill-and-restart game with n jobs (probe lengths on the grid g^k; relative levels <= K).
// usage: game n K g mode   mode 0 = always probe the lowest job, 1 = any job (finished lengths tracked)
// mode 2 = lowest job only, adversary may only finish all jobs at once
// Prints the smallest c (bisection) for which the Bellman iteration stays bounded.
#include <vector>
#include <map>
#include <unordered_map>
#include <functional>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std; typedef double D; typedef vector<int> VI;
int n,K,mode; D g; vector<D> pw;
// state: U unfinished with sorted relative levels (first = 0), f finished with levels in 1..K sorted
struct Tab{vector<VI> un,fi; vector<D> v;};
map<pair<int,int>,Tab> T; map<pair<int,int>,unordered_map<long long,int>> ix;
long long key(const VI&a,const VI&b){long long k=0;for(int x:a)k=k*64+x;for(int x:b)k=k*64+x;return k;}
void gen(int U,int f){Tab t;VI a(U,0),b(f,1);
 function<void(int)> rf=[&](int i){if(i==f){ix[{U,f}][key(a,b)]=t.un.size();t.un.push_back(a);t.fi.push_back(b);return;}
  for(int x=i?b[i-1]:1;x<=K;x++){b[i]=x;rf(i+1);}};
 function<void(int)> ru=[&](int i){if(i==U){rf(0);return;}for(int x=a[i-1];x<=K;x++){a[i]=x;ru(i+1);}};
 ru(1);t.v.assign(t.un.size(),0);T[{U,f}]=t;}
D look(VI a,VI b){ // absolute levels; returns value incl. scale
 if(a.empty())return 0; sort(a.begin(),a.end());int m=a[0];for(int&x:a)x-=m;VI c;for(int x:b)if(x>m)c.push_back(x-m);sort(c.begin(),c.end());
 pair<int,int>k(a.size(),c.size());return pw[m]*T[k].v[ix[k][key(a,c)]];}
struct Mv{int fin;int fsz;D fscale;D fcost; vector<array<D,2>> cost; vector<int> nx; vector<D> sc;};
int main(int c_,char**v_){n=atoi(v_[1]);K=atoi(v_[2]);g=atof(v_[3]);mode=atoi(v_[4]);pw.resize(3*K+5);for(size_t i=0;i<pw.size();i++)pw[i]=pow(g,i);
 for(int U=1;U<=n;U++)for(int f=0;f+U<=n;f++)if(mode==1||f==0)gen(U,f);
 auto feas=[&](D c)->bool{
  for(int U=1;U<=n;U++)for(int f=n-U;f>=0;f--){if(mode!=1&&f)continue;Tab&t=T[{U,f}];int S=t.v.size();
   // f descending: states with fewer finished-above are reached from more finished-above; same U may drop f, so iterate all f together below
  }
  for(int U=1;U<=n;U++){
   vector<int> fs;for(int f=0;f<=(mode==1?n-U:0);f++)fs.push_back(f);
   for(int f:fs){Tab&t=T[{U,f}];for(size_t s=0;s<t.v.size();s++){D q=0;for(int i=0;i<U;i++)q+=(U-i)*pw[t.un[s][i]];t.v[s]=q;}}
   if(U==1||(mode==2&&U<n))continue;
   D prev=0;int stable=0;
   for(int it=0;it<3000;it++){D mx=0,ch=0;
    for(int f:fs){Tab&t=T[{U,f}];for(int s=(int)t.v.size()-1;s>=0;s--){VI a=t.un[s],b=t.fi[s];D best=1e300;
      for(int i=0;i<(mode==1?U:1);i++){if(i&&a[i]==a[i-1])continue;VI r=a;r.erase(r.begin()+i);VI bb=b;bb.push_back(a[i]);
       D fin; if(mode==2){fin=0;for(int q=0;q<U;q++)fin+=(U-q)*pw[a[q]];}else fin=U*pw[a[i]]+look(r,mode==1?bb:VI());
       if(fin>=best)continue;
       D inc=0;for(int z=a[i]+1;z<=K;z++){int N=1;for(int x:r)N+=x>=z;for(int x:b)N+=x>=z;inc+=N*(pw[z]-pw[z-1]);
        VI q=r;q.push_back(z);D fail=U*pw[z]-c*inc+look(q,b);best=min(best,max(fin,fail));}}
      if(best>1e200)best=t.v[s]; // state at cap: cannot happen for the lowest job
      if(best>t.v[s]){ch=max(ch,(best-t.v[s])/best);t.v[s]=best;}mx=max(mx,t.v[s]);}}
    if(ch<1e-7)goto ok;if(mx>1e4*pw[K]*n*n)return false;}
   return false; ok:;}
  return true;};
 D lo=1,hi=8;while(hi-lo>2e-3){D m=(lo+hi)/2;if(feas(m))hi=m;else lo=m;}
 printf("n=%d K=%d g=%g B=%.2f mode=%d value in [%.4f,%.4f]\n",n,K,g,pw[K],mode,lo,hi);}
