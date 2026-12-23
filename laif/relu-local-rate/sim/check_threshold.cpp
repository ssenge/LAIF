// clang++ -O2 -std=c++17 check_threshold.cpp -o check_threshold && ./check_threshold
#include <array>
#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <random>
using namespace std;
using Real=long double;
using Vec=array<Real,16>;
struct Row{Real r; Vec u;};
using Net=vector<Row>;
const Real pi=acosl(-1.L);
int k;
Real dot(const Vec& x,const Vec& y){
    Real a=0; for(int i=0;i<k;i++) a+=x[i]*y[i]; return a;
}
Vec unit(Vec v){ Real l=sqrtl(dot(v,v)); for(auto& x:v)x/=l;return v;}
Real cap;
struct Best{Real ratio=1e20L,L=0; Net z;};
// Signed kernel sum, using J and a separate constant mode.
void test(Net z,Best& best){
    int m=z.size();Real mass=0;
    for(auto& w:z)mass+=w.r;
    for(int a=0;a<k;a++){Vec e{};e[a]=1;z.push_back({-1,e});}
    Real loss=(mass-k)*(mass-k),g2=0;
    for(int i=0;i<m+k;i++){
        Vec grad{};Real h=0;
        for(int j=0;j<m+k;j++){
            Real q=clamp(dot(z[i].u,z[j].u),-1.L,1.L);
            Real a=asinl(q),b=z[j].r;
            h+=b*(sqrtl(max(0.L,(1-q)*(1+q)))-1+q*a);
            if(i<m) for(int l=0;l<k;l++)grad[l]+=a*b*(z[j].u[l]-q*z[i].u[l]);
        }
        loss+=z[i].r*h;
        h+=mass-k;
        if(i<m)g2+=z[i].r*(4*h*h+dot(grad,grad));
    }
    loss/=pi;
    if(loss<cap*.01L || loss>cap)return;
    Real ratio=2/pi*sqrtl(g2)*powl(k,.25L)/powl(loss,.75L);
    if(ratio<best.ratio){z.resize(m);best={ratio,loss,z};}
}
Net family(int f,Real t,Real mass,Real p){
    Net z;
    for(int a=0;a<k;a++){
        Vec e{}; e[a]=1;
        auto add=[&](Real fraction,Real slope,int b,Real sign=1){
            Vec v=e;
            if(b<0){for(int j=0;j<k;j++)if(j!=a)v[j]=slope/sqrtl(k-1.L);}
            else v[b]+=slope;
            for(auto& x:v)x*=sign;
            z.push_back({mass*fraction,unit(v)});
        };
        int b=(a+1)%k;
        if(f==0){add(.83L,0,b);add(.17L,0,b,-1);} // exactly at poles
        if(f==1)for(int s:{-1,1})add(.5L,s*t,-1); // shared projected vector
        if(f==2)add(1,t,b);
        if(f==3)for(int s:{-1,1})for(int j=1;j<=min(2,k-1);j++)
            add(.5L/min(2,k-1),s*t,(a+j)%k);
        if(f==4)add(1,0,b);
        if(f==5){add(p,(1-p)*t,b);add(1-p,-p*t,b,-1);}
        if(f==6)add(1,t,-1);
    }
    if(f==4){Vec v{};for(int j=0;j<k;j++)v[j]=1;z.push_back({t,unit(v)});}
    return z;
}
int main(){
    mt19937 gen(731);normal_distribution<double> normal;
    for(Real bound:{1e-4L,1e-6L}){
        cap=bound;
        puts("cap k poles common-pair single cloud far unequal common-single refined loss width");
        for(k=1;k<=16;k*=2){
            printf("%.0Le %d",cap,k);Best winner;
            for(int f=0;f<=6;f++){
                if(k==1&&f){printf(" -");continue;}
                Best b;
                for(int l=0;l<24;l++){
                    Real t=powl(2.L,-l/4.L)*(f==2||f==6?sqrtl(4*cap/k):
                        f==4?sqrtl(100*cap):cbrtl(400*cap/k));
                    Real p=l%2?.8L:.65L;
                    // Search total mass about k, also compensating the light row.
                    Real center=1-(f==4?t/k:0),step=3*sqrtl(cap)/k;
                    Best local;
                    for(int pass=0;pass<6;pass++){
                        for(int j=-4;j<=4;j++)test(family(f,t,center+step*j/4,p),local);
                        if(local.z.empty())break;
                        center=local.z[0].r/(f==0?.83L:f==1?.5L:f==3?.5L/min(2,k-1):f==5?p:1.L);
                        step/=3;
                    }
                    if(local.ratio<b.ratio)b=local;
                }
                printf(" %.5Lf",b.ratio);
                if(b.ratio<winner.ratio)winner=b;
            }
            // Unconstrained row directions and masses with greedy acceptance in the band.
            for(int j=0;j<700;j++){
                Net trial=winner.z;
                Row& w=trial[gen()%trial.size()];
                Real h=sqrtl(cap)*powl(10.L,-(j%7)*.5L);
                if(gen()%2)w.r*=expl(normal(gen)*h);
                else{for(int a=0;a<k;a++)w.u[a]+=normal(gen)*h;w.u=unit(w.u);}
                test(trial,winner);
            }
            printf(" %.6Lf %.6Le %zu\n",winner.ratio,winner.L,winner.z.size());
        }
    }
}
