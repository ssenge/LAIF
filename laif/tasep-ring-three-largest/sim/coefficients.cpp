#include "q.hpp"
int n;
int main(int c,char**v){n=atoi(v[1]);int full=c>2;auto A=build(full?n-1:n-2);auto&L=A[n-2];size_t mm=0,tot=0;for(auto&p:L.v)mm=max(mm,p.size()),tot+=p.size();
 printf("n=%d words %zu max monomials %zu total %zu\n",n,L.w.size(),mm,tot);
 int bad=0;for(auto&z:L.w){int s=0;while(z[s]!=n-2)s++;while(z[s])s=(s+1)%n;int p=s;do s=(s+1)%n;while(z[s]);int q=s;
  P Tq=T(L,z,q),Tp=T(L,z,p),d=sub(Tq,Tp);
  P sum=Tq;add(sum,Tp,0);for(int a=1;a<=n-2;a++)add(sum,L(z),var(a),-1);norm(sum);if(!sum.empty())puts("SUM IDENTITY FAILS");
  if(full){Wd a=z,b=z;a[p]=n-1;b[q]=n-1;if(sub(A[n-1](a),A[n-1](b))!=d){puts("REDUCTION WRONG");return 1;}}
  if(neg(d)){if(bad++<5){printf("BAD %s neg %d of %zu\n",str(z).c_str(),neg(d),d.size());int k=0;for(auto&x:d)if(x.second<0&&k++<3)printf("   %lld %s\n",x.second,mon(x.first).c_str());}}}
 printf("bad words %d\n",bad);}
