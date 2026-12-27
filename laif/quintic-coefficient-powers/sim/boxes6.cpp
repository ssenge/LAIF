// Rigorous interval bisection for degree 6, k = 3 (Lemma 9) and k = 2 (Lemma 10). See README.md.
// usage: boxes6 m1 m2 m3 chart q0 q1 [pad]    (m3 = 0: k = 2, chart e|g ; k = 3: chart v)
// Every double operation is widened outwards by >= 1 ulp; log/exp are own series with explicit tails.
// Compile: clang++ -O2 -std=c++17 -ffp-contract=off
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
typedef double D; const D INF=INFINITY;
// r - |r| 2^-52 - 1e-300 <= pred(r): |r| 2^-52 >= ulp(r)
static inline D dn(D x){return x-(fabs(x)*0x1p-52+1e-300);} static inline D up(D x){return x+(fabs(x)*0x1p-52+1e-300);}
struct I{D a,b;};
static inline I pt(D x){return {x,x};}
static inline I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};}
static inline I operator-(I x,I y){return {dn(x.a-y.b),up(x.b-y.a)};}
static inline I operator*(I x,I y){D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;
  return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I inv(I y){if(!(y.a>0)){puts("div");exit(2);} return {dn(1/y.b),up(1/y.a)};}
static inline I operator/(I x,I y){return x*inv(y);}
static inline I cap(I x,I y){I r={max(x.a,y.a),min(x.b,y.b)}; if(r.a>r.b){puts("empty");exit(2);} return r;}
static I LN2,RK[24],RJ[17];
static I logser(D m){I s=(pt(m)-pt(1))/(pt(m)+pt(1)),s2=s*s,r=pt(0);
  for(int k=23;k>=1;k-=2) r=r*s2+RK[k]; r=pt(2)*s*r; return r+I{-1e-18,1e-18};}
static I lg(D x){int e; D m=frexp(x,&e); if(m<0.7071){m*=2;e--;} return logser(m)+pt(e)*LN2;}
static I ex(D x){ if(x<-600) return {0,1e-250};
  D k=nearbyint(x/0.6931471805599453); I r=pt(x)-pt(k)*LN2; if(!(r.a>-0.36&&r.b<0.36)){puts("red");exit(2);}
  I s=pt(1); for(int j=16;j>=1;j--) s=pt(1)+r*s*RJ[j];
  s=s+I{-1e-21,1e-21}; D c=ldexp(1.0,(int)k); return {s.a*c,s.b*c};}
typedef vector<array<D,3>> P2; // monomials c t^i u^j, c > 0, constant term present
struct Seq{int n; vector<P2> a; vector<int> al,be; vector<D> newt;
  Seq(int m1,int m2,int m3){n=m1+m2+m3; auto C=[](int n,int k){D r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return r;};
    for(int j=0;j<=n;j++){int A=max(0,j-m1),B=max(0,j-m1-m2);al.push_back(A);be.push_back(B);P2 p;
      for(int y=0;y<=m2;y++)for(int z=0;z<=m3;z++){int x=j-y-z;if(x<0||x>m1)continue;p.push_back({C(m1,x)*C(m2,y)*C(m3,z),(D)(y+z-A),(D)(z-B)});}
      a.push_back(p);}
    for(int j=0;j<=n;j++)newt.push_back(j&&j<n?up((D)(j*(n-j))/((j+1)*(n-j+1))):0);}};
static I ipow(I t,int k){I r=pt(1);while(k--)r=r*t;return r;}
static I ev(const P2&p,I t,I u,int d){I r=pt(0); // value (d=0) or partial derivative
  for(auto&m:p){int i=m[1],j=m[2];D c=m[0];if(d==1){if(!i)continue;c*=i;i--;}if(d==2){if(!j)continue;c*=j;j--;}r=r+pt(c)*ipow(t,i)*ipow(u,j);}return r;}
struct Du{I v,d[4];}; // variables t,u,q,x
static Du con(D c){return {pt(c),{pt(0),pt(0),pt(0),pt(0)}};}
static Du operator+(const Du&x,const Du&y){Du r;r.v=x.v+y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]+y.d[i];return r;}
static Du operator-(const Du&x,const Du&y){Du r;r.v=x.v-y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]-y.d[i];return r;}
static Du operator*(const Du&x,const Du&y){Du r;r.v=x.v*y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]*y.v+x.v*y.d[i];return r;}
// N_j and d log N_j ; grad only if t.a>0 and u.a>0
static void Nj(const Seq&S,I t,I u,bool g,vector<I>&N,vector<array<I,2>>&dl){int n=S.n;vector<I>a(n+1);vector<array<I,2>>l(n+1);
  for(int j=0;j<=n;j++){a[j]=ev(S.a[j],t,u,0);if(g)for(int d=0;d<2;d++){l[j][d]=ev(S.a[j],t,u,d+1)/a[j]+pt(d?S.be[j]:S.al[j])/(d?u:t);}}
  N.assign(n,pt(0));dl.assign(n,{pt(0),pt(0)});
  for(int j=1;j<n;j++){I x=a[j-1]*a[j+1]/(a[j]*a[j]);if(S.al[j-1]+S.al[j+1]-2*S.al[j])x=x*t;if(S.be[j-1]+S.be[j+1]-2*S.be[j])x=x*u;
    N[j]=cap(x,{0,S.newt[j]});if(g)for(int d=0;d<2;d++)dl[j][d]=l[j-1][d]+l[j+1][d]-pt(2)*l[j][d];}}
static int eqs(const Seq&F,const Seq&W,char ch,I t,I u,I q,I x,bool g,Du*E){
  vector<I>N,M;vector<array<I,2>>dn_,dm;Nj(F,t,u,g,N,dn_);Nj(W,t,u,g,M,dm);
  Du R[6],L[4];
  for(int j=1;j<6;j++){I lo=N[j].a>0?lg(N[j].a):I{-INF,-INF},hi=N[j].b>0?lg(N[j].b):I{-1e4,-1e4};
    // N^q increasing in N, decreasing in q
    R[j]=con(0);R[j].v={N[j].a>0?max(0.,ex(min(0.,dn(q.b*lo.a))).a):0.,min(1.,ex(min(0.,up(q.a*hi.b))).b)};
    if(g){if(!(N[j].a>0)){puts("N");exit(2);}I l={lo.a,min(hi.b,0.)};R[j].d[0]=R[j].v*q*dn_[j][0];R[j].d[1]=R[j].v*q*dn_[j][1];R[j].d[2]=R[j].v*l;}}
  for(int j=1;j<W.n;j++){L[j]=con(0);L[j].v=M[j];if(g){L[j].d[0]=M[j]*dm[j][0];L[j].d[1]=M[j]*dm[j][1];}}
  Du X=con(0);X.v=x;X.d[3]=pt(1);Du Y=con(0);Y.v=inv(x);Y.d[3]=pt(0)-Y.v*Y.v;Du one=con(1);
  if(ch=='v'){Du l=L[1]*Y,m=L[2]*X,r34=R[3]*R[4];
    E[0]=l*R[1]*R[2]*R[2]-R[2]+X*(one-m);
    E[1]=l*R[2]-one+X*(one-m*R[3]);
    E[2]=l-one+R[3]*X*(one-m*R[4]*R[3]);
    E[3]=l-R[3]+r34*R[3]*X*(one-m*R[5]*r34);
    return 4;}
  if(ch=='e'){Du h=L[2]*Y,G=h*R[3],e2=R[2]*X; // e=x, g=mu R3/e, h=g/R3
    E[0]=one-e2*(one-L[1]*R[1]*e2)-h*(one-L[3]*G);
    E[1]=one-X*(one-L[1]*e2)-G*(one-L[3]*R[4]*G);
    E[2]=R[3]-X*(one-L[1]*X)-R[3]*R[4]*G*(one-L[3]*R[5]*R[4]*G);
    return 3;}
  Du h=L[2]*Y,e=h*R[3],g4=R[4]*X; // g=x, e=mu R3/g, h=e/R3
  E[0]=R[3]-R[3]*R[2]*e*(one-L[1]*R[1]*R[2]*e)-X*(one-L[3]*X);
  E[1]=one-e*(one-L[1]*R[2]*e)-X*(one-L[3]*g4);
  E[2]=one-h*(one-L[1]*e)-g4*(one-L[3]*R[5]*g4);
  return 3;}
struct Box{D a[4],b[4];};
int main(int n,char**v){
  for(int k=1;k<24;k++)RK[k]=inv(pt(k));for(int k=1;k<17;k++)RJ[k]=inv(pt(k));
  {I s=inv(pt(3)),s2=s*s,r=pt(0);for(int k=37;k>=1;k-=2)r=r*s2+inv(pt(k));LN2=pt(2)*s*r+I{-1e-18,1e-18};}
  int m[3]={atoi(v[1]),atoi(v[2]),atoi(v[3])};bool k3=m[2]>0;char ch=v[4][0];if((ch=='v')!=k3){puts("chart");return 2;}
  Seq F(m[0],m[1],m[2]),W(m[0]-1,m[1]-1,k3?m[2]-1:0);
  if(v[5][0]=='-'){ // read points from stdin, print value, width, 4 derivatives of each equation (for check.py, checkgrad.py)
    D a,b,c,x;while(scanf("%lf %lf %lf %lf",&a,&b,&c,&x)==4){Du E[4];int ne=eqs(F,W,ch,pt(a),pt(b),pt(c),pt(x),true,E);
      for(int i=0;i<ne;i++){printf("%.15g %.3g",E[i].v.a,E[i].v.b-E[i].v.a);for(int d=0;d<4;d++)printf(" %.12g",E[i].d[d].a);puts("");}}return 0;}
  D q0=dn(atof(v[5])),q1=up(atof(v[6])),pad=n>7?atof(v[7]):0;
  vector<Box> st={{{0,k3?0.:1.,q0,k3?.2:.5},{1,1,q1,k3?9.2:8.5}}};
  long tot=0,leaf[3]={0,0,0};D mm=INF;
  while(!st.empty()){Box B=st.back();st.pop_back();tot++;if(tot%4000000==0){fprintf(stderr,"%ld st %zu t[%g %g] u[%g %g] q[%g %g] x[%g %g]\n",tot,st.size(),B.a[0],B.b[0],B.a[1],B.b[1],B.a[2],B.b[2],B.a[3],B.b[3]);}
    bool g=B.a[0]>1e-30&&B.a[1]>1e-30;Du E[4],Z[4];I X[4],C[4],H[4];D c[4];
    for(int i=0;i<4;i++){X[i]={B.a[i],B.b[i]};c[i]=(B.a[i]+B.b[i])/2;C[i]=pt(c[i]);H[i]=X[i]-C[i];}
    int ne=eqs(F,W,ch,X[0],X[1],X[2],X[3],g,E);bool ok=false;
    for(int i=0;i<ne;i++){D s=max(E[i].v.a,-E[i].v.b);if(s>pad){ok=true;mm=min(mm,s);}}
    if(ok){leaf[0]++;continue;}
    D sc[4]={0,0,0,0};
    if(g){eqs(F,W,ch,C[0],C[1],C[2],C[3],false,Z);
      for(int i=0;i<ne&&!ok;i++){I s=Z[i].v;for(int d=0;d<4;d++){I y=E[i].d[d]*H[d];s=s+y;sc[d]=max(sc[d],y.b-y.a);}
        D w=max(s.a,-s.b);if(w>pad){ok=true;mm=min(mm,w);}}
      if(ok){leaf[1]++;continue;}
      // linear combinations of the equations: rows of an approximate inverse Jacobian (any real row is legitimate)
      int id[4]={0,1,2,3};if(!k3){id[1]=2;id[2]=3;}
      D A[4][8];for(int i=0;i<ne;i++)for(int j=0;j<ne;j++){A[i][j]=(E[i].d[id[j]].a+E[i].d[id[j]].b)/2;A[i][ne+j]=i==j;}
      bool sing=false;for(int p=0;p<ne;p++){int r=p;for(int i=p;i<ne;i++)if(fabs(A[i][p])>fabs(A[r][p]))r=i;if(!(fabs(A[r][p])>1e-9)){sing=true;break;}
        swap(A[p],A[r]);D z=A[p][p];for(int j=0;j<2*ne;j++)A[p][j]/=z;for(int i=0;i<ne;i++)if(i!=p){z=A[i][p];for(int j=0;j<2*ne;j++)A[i][j]-=z*A[p][j];}}
      if(!sing)for(int r=0;r<ne&&!ok;r++){D nr=0;for(int i=0;i<ne;i++)nr=max(nr,fabs(A[r][ne+i]));I s=pt(0);
        for(int i=0;i<ne;i++)s=s+pt(A[r][ne+i]/nr)*Z[i].v;
        for(int d=0;d<4;d++){I y=pt(0);for(int i=0;i<ne;i++)y=y+pt(A[r][ne+i]/nr)*E[i].d[d];s=s+y*H[d];}
        D w=max(s.a,-s.b);if(w>pad){ok=true;mm=min(mm,w);}}
      if(ok){leaf[2]++;continue;}
    }else{for(int d=0;d<2;d++)sc[d]=B.a[d]>0?(B.b[d]-B.a[d])/B.b[d]*.3:pow(B.b[d],.2);
      sc[2]=B.b[2]-B.a[2];sc[3]=(B.b[3]-B.a[3])/B.a[3];}
    if(!k3)sc[1]=0;
    int x=max_element(sc,sc+4)-sc;
    D s=c[x];if(x<2){if(B.a[x]==0)s=B.b[x]>.9?.25:B.b[x]/8;else if(B.b[x]>2*B.a[x])s=sqrt(B.a[x]*B.b[x]);}
    if(!(s>B.a[x]&&s<B.b[x])||B.b[x]<1e-200||B.b[x]-B.a[x]<1e-9*B.b[x]){printf("STUCK t %g u %g q %g x %g dim %d\n",B.a[0],B.a[1],B.a[2],B.a[3],x);return 1;}
    Box Q=B;B.b[x]=s;Q.a[x]=s;st.push_back(B);st.push_back(Q);}
  printf("(%d,%d,%d) %c q[%s,%s] pad %g PROVED boxes %ld leaves naive %ld mvt %ld comb %ld min margin %.2e\n",m[0],m[1],m[2],ch,v[5],v[6],pad,tot,leaf[0],leaf[1],leaf[2],mm);}
