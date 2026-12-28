// Fast exact game value (lowest job always probed). usage: dp n K g fluid mode
// fluid=0: exact n-job accounting; fluid=1: jobs are batches of mass 1 (OPT self term 1/2, completion inside a batch averaged).
// mode 0: adversary decides job by job; mode 2: adversary may only finish all jobs at once.
#include <vector>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std; typedef double D; typedef vector<int> VI;
int n,K,fl,mode; D g,h; vector<D> pw; long long C[80][80];
long long rk(const int*a,int m){long long r=0;for(int i=0;i<m;i++)r+=C[a[i]+i][i+1];return r;} // a sorted, entries 0..K
int main(int ac,char**v){n=atoi(v[1]);K=atoi(v[2]);g=atof(v[3]);fl=atoi(v[4]);mode=atoi(v[5]);h=fl?.5:1;
 pw.resize(2*K+2);for(int i=0;i<(int)pw.size();i++)pw[i]=pow(g,i);
 for(int i=0;i<80;i++){C[i][0]=1;for(int j=1;j<80;j++)C[i][j]=i?C[i-1][j-1]+(j<=i-1?C[i-1][j]:0):0;}
 vector<vector<D>> V(n+1),Q(n+1); vector<vector<int>> nx(n+1),fx(n+1); vector<vector<unsigned char>> ns(n+1),fs(n+1); vector<vector<float>> dum;
 vector<vector<D>> inc(n+1);
 for(int U=1;U<=n;U++){int m=U-1;long long S=C[K+m][m];V[U].resize(S);Q[U].resize(S);if(U==1||(mode==2&&U<n)){Q[1][0]=h;V[1][0]=h;if(U==1)continue;}
  nx[U].resize(S*K);ns[U].resize(S*K);inc[U].resize(S*K);fx[U].resize(S);fs[U].resize(S);
  VI a(m,0);
  while(1){long long r=rk(a.data(),m);D q=(U-1+h);for(int i=0;i<m;i++)q+=(m-1-i+h)*pw[a[i]];Q[U][r]=q;
   {int b=a[0];VI c(a.begin()+1,a.end());for(int&x:c)x-=b;fx[U][r]=rk(c.data(),m-1);fs[U][r]=b;}
   D ic=0;for(int z=1;z<=K;z++){D N=h;for(int x:a)N+=x>=z;ic+=N*(pw[z]-pw[z-1]);inc[U][r*K+z-1]=ic;
    VI c=a;c.push_back(z);sort(c.begin(),c.end());int b=c[0];c.erase(c.begin());for(int&x:c)x-=b;nx[U][r*K+z-1]=rk(c.data(),m);ns[U][r*K+z-1]=b;}
   int i=0;while(i<m&&a[i]==(i+1<m?a[i+1]:K))i++;if(i==m)break;a[i]++;for(int j=0;j<i;j++)a[j]=0;}}
 auto feas=[&](D c){for(int U=2;U<=n;U++){if(mode==2&&U<n)continue;V[U]=Q[U];long long S=V[U].size();D cap=1e4*pw[K]*n*n;
   vector<D> fin(S);for(long long r=0;r<S;r++)fin[r]=mode==2?Q[U][r]:(U-1+h)+pw[fs[U][r]]*V[U-1][fx[U][r]];
   for(int it=0;;it++){D ch=0,mx=0;for(long long r=S-1;r>=0;r--){D best=1e300;for(int z=0;z<K;z++){long long k=r*K+z;D f=U*pw[z+1]-c*inc[U][k]+pw[ns[U][k]]*V[U][nx[U][k]];if(f<best)best=f;}
      best=max(best,fin[r]);if(best>V[U][r]){ch=max(ch,(best-V[U][r])/best);V[U][r]=best;}mx=max(mx,V[U][r]);}
     if(ch<1e-7)break;if(mx>cap||it>4000)return false;}}
  return true;};
 D lo=2,hi=7;while(hi-lo>2e-3){D m=(lo+hi)/2;if(feas(m))hi=m;else lo=m;}
 printf("n=%d K=%d g=%g B=%.2f fluid=%d mode=%d value in [%.4f,%.4f]\n",n,K,g,pw[K],fl,mode,lo,hi);fflush(stdout);}
