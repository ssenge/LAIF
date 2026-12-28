// checks every identity and inequality used in README.md, coefficientwise
#include "ev.hpp"
int n,M0;vector<Lv> A;
int main(int c,char**v){n=atoi(v[1]);int M=atoi(v[2]);A=build(M);auto die=[](const char*s){printf("FAIL %s\n",s);exit(1);};
 for(int m=1;m<=M;m++){M0=m;int r=n-m;auto E=[=](int d,Fn f){return [=](const Wd&z,const H&k){P b=f(z,k),q;for(int i=1;i<=m;i++){if(d==1)add(q,b,var(i));else if(d==0)add(q,b,2*var(i));else for(int j=i+(d==2);j<=m;j++)add(q,b,var(i)+var(j));}norm(q);return q;};};
  auto S=[](int i){return to_string(i);};string s1,e,p2,cp;
  for(int i=1;i<=r;i++){s1+=S(i)+"|";for(int j=1;j<i;j++)e+=(i==r&&j==1?"1 "+S(r):S(i)+" "+S(j))+"|";}
  for(int i=2;i<=r;i++)for(int j=i;j<=r;j++)if(i<r)p2+="1 "+S(i)+" "+S(j)+"|";p2+=S(r)+" 1 "+S(r);
  Fn Y=ex(""),y=prod("");vector<pair<string,Fn>> zero,pos;
  if(r>=2)zero.push_back({"e1=sum",mn(E(1,y),ex(s1))});
  if(r>=3){zero.push_back({"h2=E",mn(E(3,y),ex(e))});zero.push_back({"P2 identity",mn(mn(E(2,ex("1")),E(1,ex("1 1"))),ex(p2))});pos.push_back({"P",mn(E(2,y),ex("1 1"))});
   string a=S(r),b="1";zero.push_back({"relation on y",ex(a+" 1 "+a+"|1 1 "+a+"-1 "+a+" "+a+"-1 "+a+" 1")});}
  int cnt=0;for(auto&z:A[m].w)for(int s=0;s<n;s++)if(!z[s]){H h;for(int i=0;i<n;i++)if(!z[(s+i)%n])h.push_back((s+i)%n);cnt++;
   for(auto&f:zero)if(!f.second(z,h).empty())die(f.first.c_str());for(auto&f:pos)if(neg(f.second(z,h)))die(f.first.c_str());
   if(m<M){Wd w=z;w[h[0]]=m+1;string g;for(int i=r;i>=2;i--)g+=" t"+S(i);if(prod(g)(z,h)!=A[m+1](w))die("product formula");}}
  // S and the final bound: first hole after the letter m
  int eq=0;if(r>=2)for(auto&z:A[m].w){int s=0;while(z[s]!=m)s++;H h;for(int i=1;i<n;i++)if(!z[(s+i)%n])h.push_back((s+i)%n);P d=mn(E(2,y),E(1,ex("1")))(z,h);if(neg(d))die("S");eq+=d.empty();
   if(r==2&&neg(mn(E(1,ex("2-1")),E(0,y))(z,h)))die("final");}
  printf("n=%d m=%d r=%d: all checks pass on %d (word, hole) pairs; equality in S for %d of %zu words\n",n,m,r,cnt,eq,A[m].w.size());fflush(stdout);}}
