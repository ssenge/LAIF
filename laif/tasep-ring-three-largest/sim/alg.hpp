#include "q.hpp"
typedef vector<int> H; typedef function<P(const Wd&,const H&)> Fn;   // functions of a word with labelled holes (cyclic order h[0],h[1],..)
extern vector<Lv> A;
inline Fn mv(int e,Fn f){return [=](const Wd&z,const H&h){int s0=h[e];vector<int> rec;int mx=0;for(int s=(s0+1)%n;z[s];s=(s+1)%n)if(z[s]>mx){mx=z[s];rec.push_back(s);}
 P r;for(int R=1;R<1<<rec.size();R++){Wd u=z;int g=s0,mn=0;for(size_t i=0;i<rec.size();i++)if(R>>i&1){u[g]=z[rec[i]];if(!mn)mn=u[g];g=rec[i];u[g]=0;}H k=h;k[e]=g;add(r,f(u,k),var(mn));}norm(r);return r;};}
// coefficient of t_M^k in [z with letter M at hole i], M = largest letter + 1
inline Fn co(int M,int i,int k){return [=](const Wd&z,const H&h){Wd w=z;w[h[i]]=M;P r;for(auto&x:A[M](w))if((x.first>>(6*(M-1))&63)==(U)k)r.push_back({x.first-(U)k*var(M),x.second});return r;};}
inline Fn pl(Fn a,Fn b,int c=1){return [=](const Wd&z,const H&h){P r=a(z,h);add(r,b(z,h),0,c);norm(r);return r;};}
inline Fn mn(Fn a,Fn b){return pl(a,b,-1);}
inline void test(const char*nm,int m,Fn f){int bad=0,pos=0,zero=0;string ex;for(auto&z:A[m].w)for(int s=0;s<n;s++)if(!z[s]){H h;for(int i=0;i<n;i++)if(!z[(s+i)%n])h.push_back((s+i)%n);P r=f(z,h);if(neg(r)){bad++;if(ex.empty())ex=str(z)+"@"+to_string(s);}else if(r.empty())zero++;else pos++;}
 printf("  %-40s pos %d zero %d fail %d %s\n",nm,pos,zero,bad,ex.c_str());fflush(stdout);}
