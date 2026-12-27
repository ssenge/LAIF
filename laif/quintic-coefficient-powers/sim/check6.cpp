// Second program for Lemmas 9 and 10: check of the critical equations L(W X^i)=0, i=0..k, degree n=6.
// Everything is generated from log-exponent vectors: monomial c_{i,j}/c_{i,ref}, c_{i,j}=w_j b_{i+j}, b_j=a_j^q s^j.
// Mean value form in the coordinates (log t, log u, q, log x). Arithmetic layer as in boxes.cpp.
// usage: check6 m1 m2 m3 chart(v|e|g) q0 q1 x0 x1 [comb=1] | check6 m1 m2 m3 chart -   (points from stdin)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
typedef double D; const D INF=INFINITY;
static inline D dn(D x){return nextafter(x,-INF);} static inline D up(D x){return nextafter(x,INF);}
struct I{D a,b;};
static inline I pt(D x){return {x,x};}
static inline I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};}
static inline I operator-(I x,I y){return {dn(x.a-y.b),up(x.b-y.a)};}
static inline I operator*(I x,I y){D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;
  return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I operator/(I x,I y){if(!(y.a>0)){puts("div");exit(2);} return x*I{dn(1/y.b),up(1/y.a)};}
static I LN2;
static I logser(D m){I s=(pt(m)-pt(1))/(pt(m)+pt(1)),s2=s*s,r=pt(0);
  for(int k=23;k>=1;k-=2) r=r*s2+pt(1)/pt(k); r=pt(2)*s*r; return r+I{-1e-18,1e-18};}
static I lg(D x){int e; D m=frexp(x,&e); if(m<0.7071){m*=2;e--;} return logser(m)+pt(e)*LN2;}
static I ex(D x){ if(x<-600) return {0,1e-250};
  D k=nearbyint(x/0.6931471805599453); I r=pt(x)-pt(k)*LN2; if(!(r.a>-0.36&&r.b<0.36)){puts("red");exit(2);}
  I s=pt(1); for(int j=16;j>=1;j--) s=pt(1)+r*s/pt(j);
  s=s+I{-1e-21,1e-21}; D c=ldexp(1.0,(int)k); return {s.a*c,s.b*c};}
static I lgI(I x){return {lg(x.a).a,lg(x.b).b};}
struct Mon{int c,i,j;};                       // c t^i u^j
struct Poly{int n; vector<Mon> a[7]; int al[7],be[7]; D nw[7];};
static Poly mk(int m1,int m2,int m3){          // coefficients of (1+X)^m1 (1+tX)^m2 (1+tuX)^m3 by repeated multiplication
  Poly P; P.n=m1+m2+m3; vector<vector<vector<int>>> c(7,vector<vector<int>>(7,vector<int>(7,0))); c[0][0][0]=1;
  auto mult=[&](int di,int dj){for(int k=6;k>=1;k--)for(int i=di;i<7;i++)for(int j=dj;j<7;j++)c[k][i][j]+=c[k-1][i-di][j-dj];};
  for(int i=0;i<m1;i++)mult(0,0);for(int i=0;i<m2;i++)mult(1,0);for(int i=0;i<m3;i++)mult(1,1);
  for(int k=0;k<=P.n;k++){int A=99,B=99;for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(c[k][i][j]){A=min(A,i);B=min(B,j);}
    if(!c[k][A][B]){puts("corner");exit(2);} P.al[k]=A;P.be[k]=B;
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(c[k][i][j])P.a[k].push_back({c[k][i][j],i-A,j-B});}
  for(int j=1;j<P.n;j++)P.nw[j]=up((D)(j*(P.n-j))/(D)((j+1)*(P.n-j+1)));
  return P;}
struct NN{I N[7],lN[7],dt[7],du[7];};          // N_j, log N_j, d log N_j / d log t, / d log u
static void eval(const Poly&P,I t,I u,bool g,NN&o){I v[7],pt_[7],pu_[7],T[7],U[7];T[0]=U[0]=pt(1);
  for(int i=1;i<7;i++){T[i]=T[i-1]*t;U[i]=U[i-1]*u;T[i].a=max(T[i].a,0.);U[i].a=max(U[i].a,0.);}
  for(int k=0;k<=P.n;k++){I s=pt(0),x=s,y=s;for(auto&m:P.a[k]){I z=pt(m.c)*T[m.i]*U[m.j];z.a=max(z.a,0.);s=s+z;if(g){x=x+pt(m.i)*z;y=y+pt(m.j)*z;}}
    v[k]=s;if(g){pt_[k]=x/s+pt(P.al[k]);pu_[k]=y/s+pt(P.be[k]);}}
  for(int j=1;j<P.n;j++){I x=v[j-1]*v[j+1]/(v[j]*v[j]);int A=P.al[j-1]+P.al[j+1]-2*P.al[j],B=P.be[j-1]+P.be[j+1]-2*P.be[j];
    if(A<0||A>1||B<0||B>1){puts("exp");exit(2);} if(A)x=x*t;if(B)x=x*u;x.a=max(x.a,0.);x.b=min(x.b,P.nw[j]);if(!(x.a<=x.b)){puts("empty");exit(2);}
    o.N[j]=x;if(g){if(!(x.a>0)){puts("N0");exit(2);}o.lN[j]=lgI(x);
      o.dt[j]=pt_[j-1]+pt_[j+1]-pt(2)*pt_[j];o.du[j]=pu_[j-1]+pu_[j+1]-pt(2)*pu_[j];}}}
static I pw(I n,I q){D lo=0,hi=0;if(n.a>0)lo=max(0.,ex(dn(q.b*lg(n.a).a)).a);
  if(n.b>0)hi=min(1.,ex(min(0.,up(q.a*lg(n.b).b))).b);return {lo,hi};}
// exponent vector: R1..R5, M1..M3, x
struct Ex{int R[7],M[7],x;Ex(){for(int i=0;i<7;i++)R[i]=M[i]=0;x=0;}};
static Ex operator+(Ex a,const Ex&b){for(int i=0;i<7;i++){a.R[i]+=b.R[i];a.M[i]+=b.M[i];}a.x+=b.x;return a;}
static Ex neg(Ex a){for(int i=0;i<7;i++){a.R[i]*=-1;a.M[i]*=-1;}a.x*=-1;return a;}
struct Sys{int ne,nt;Ex m[4][5];};
static Sys gen(int k,char ch){ // ratio r(i,j)=c_{i,j+1}/c_{i,j}=(w_{j+1}/w_j)(b_{i+j+1}/b_{i+j}); w_{j+1}/w_j = M_j w_j/w_{j-1}; rho_{m+1}=R_m rho_m
  int d=6-k,jp,ip,sg; // pivot r(ip,jp)=x^sg
  if(ch=='v'){ip=1;jp=1;sg=1;}else if(ch=='e'){ip=1;jp=1;sg=-1;}else{ip=1;jp=2;sg=1;}
  auto r=[&](int i,int j){Ex e;e.x=sg;for(int a=jp;a<j;a++)e.M[a+1]++;for(int a=j;a<jp;a++)e.M[a+1]--;
    int m=i+j+1,mp=ip+jp+1;for(int a=mp;a<m;a++)e.R[a]++;for(int a=m;a<mp;a++)e.R[a]--;return e;};
  Sys S;S.ne=k+1;S.nt=d+1;int ref=k==3?1:2;
  for(int i=0;i<=k;i++){for(int j=0;j<=d;j++){Ex e;for(int a=ref;a<j;a++)e=e+r(i,a);for(int a=j;a<ref;a++)e=e+neg(r(i,a));S.m[i][j]=e;}
    for(int l=0;l<7;l++){int lo=0;for(int j=0;j<=d;j++)lo=min(lo,S.m[i][j].R[l]);for(int j=0;j<=d;j++)S.m[i][j].R[l]-=lo;
      for(int j=0;j<=d;j++)if(S.m[i][j].M[l]<0){puts("Mneg");exit(2);}}}
  return S;}
struct V{I v,d[4];};
static void sys(const Sys&S,const Poly&F,const Poly&W,I t,I u,I q,I x,bool g,V*E){
  static NN f,w;eval(F,t,u,g,f);eval(W,t,u,g,w);I R[7][6],M[7][6],X[9];
  for(int j=1;j<6;j++){R[j][0]=pt(1);I r=pw(f.N[j],q);for(int e=1;e<6;e++){R[j][e]=R[j][e-1]*r;R[j][e].a=max(R[j][e].a,0.);}}
  for(int j=1;j<W.n;j++){M[j][0]=pt(1);for(int e=1;e<6;e++){M[j][e]=M[j][e-1]*w.N[j];M[j][e].a=max(M[j][e].a,0.);}}
  X[4]=pt(1);for(int e=1;e<=4;e++){X[4+e]=X[3+e]*x;X[4-e]=X[5-e]/x;}
  for(int i=0;i<S.ne;i++){V s;s.v=pt(0);for(int d=0;d<4;d++)s.d[d]=pt(0);
    for(int j=0;j<S.nt;j++){const Ex&e=S.m[i][j];I z=X[4+e.x],lt=pt(0),lu=pt(0),lq=pt(0);
      for(int l=1;l<6;l++)if(e.R[l]){z=z*R[l][e.R[l]];if(g){I c=pt(e.R[l]);lt=lt+c*f.dt[l];lu=lu+c*f.du[l];lq=lq+c*f.lN[l];}}
      if(g){lt=lt*q;lu=lu*q;}
      for(int l=1;l<W.n;l++)if(e.M[l]){z=z*M[l][e.M[l]];if(g){I c=pt(e.M[l]);lt=lt+c*w.dt[l];lu=lu+c*w.du[l];}}
      if(j&1)z=pt(0)-z; s.v=s.v+z;if(g){s.d[0]=s.d[0]+z*lt;s.d[1]=s.d[1]+z*lu;s.d[2]=s.d[2]+z*lq;s.d[3]=s.d[3]+z*pt(e.x);}}
    E[i]=s;}}
struct Box{D a[4],b[4];};
int main(int n,char**v){
  {I s=pt(1)/pt(3),s2=s*s,r=pt(0);for(int k=37;k>=1;k-=2)r=r*s2+pt(1)/pt(k);LN2=pt(2)*s*r+I{-1e-18,1e-18};}
  int m[3]={atoi(v[1]),atoi(v[2]),atoi(v[3])};bool k3=m[2]>0;char ch=v[4][0];if(m[0]+m[1]+m[2]!=6||(ch=='v')!=k3)return 2;
  Poly F=mk(m[0],m[1],m[2]),W=mk(m[0]-1,m[1]-1,k3?m[2]-1:0);Sys S=gen(k3?3:2,ch);V E[4],Z[4];
  if(v[5][0]=='-'){D a,b,c,x;while(scanf("%lf %lf %lf %lf",&a,&b,&c,&x)==4){sys(S,F,W,pt(a),pt(b),pt(c),pt(x),true,E);
      for(int i=0;i<S.ne;i++){printf("%.17g %.17g",E[i].v.a,E[i].v.b);for(int d=0;d<4;d++)printf(" %.12g",E[i].d[d].a);puts("");}}return 0;}
  bool comb=n>9?atoi(v[9]):true;
  vector<Box> st={{{0,k3?0.:1.,dn(atof(v[5])),dn(atof(v[7]))},{1,1,up(atof(v[6])),up(atof(v[8]))}}};
  long tot=0,leaf[3]={0,0,0};D mm=INF,qneg=0;
  while(!st.empty()){Box B=st.back();st.pop_back();tot++;
    bool g=B.a[0]>1e-40&&B.a[1]>1e-40;I X[4],H[4];D c[4];bool ok=false;
    for(int i=0;i<4;i++){X[i]={B.a[i],B.b[i]};c[i]=B.a[i]+(B.b[i]-B.a[i])/2;}
    sys(S,F,W,X[0],X[1],X[2],X[3],g,E);int ne=S.ne;
    for(int i=0;i<ne;i++){D s=max(E[i].v.a,-E[i].v.b);if(s>0){ok=true;mm=min(mm,s);break;}}
    if(ok){leaf[0]++;continue;}
    D sc[4]={0,0,0,0};
    if(g){for(int i=0;i<4;i++)if(i==2)H[i]=X[i]-pt(c[i]);else {if(B.a[i]==B.b[i])H[i]=pt(0);else H[i]=lgI(X[i])-lg(c[i]);}
      sys(S,F,W,pt(c[0]),pt(c[1]),pt(c[2]),pt(c[3]),false,Z);
      for(int i=0;i<ne&&!ok;i++){I s=Z[i].v;for(int d=0;d<4;d++){I y=E[i].d[d]*H[d];s=s+y;sc[d]=max(sc[d],y.b-y.a);}
        D w=max(s.a,-s.b);if(w>0){ok=true;mm=min(mm,w);}}
      if(ok){leaf[1]++;continue;}
      if(comb){ // weights y with y^T J e_d = 0 for all but one coordinate, from midpoint Jacobian (least change: Gauss-Jordan on J^T)
        int id[4]={0,1,2,3};if(!k3){id[1]=2;id[2]=3;}
        for(int keep=0;keep<ne&&!ok;keep++){D A[4][5];for(int r=0;r<ne;r++){for(int i=0;i<ne;i++)A[r][i]=(E[i].d[id[r]].a+E[i].d[id[r]].b)/2;A[r][ne]=r==keep;}
          bool sing=false;for(int p=0;p<ne&&!sing;p++){int r=p;for(int i=p;i<ne;i++)if(fabs(A[i][p])>fabs(A[r][p]))r=i;if(!(fabs(A[r][p])>1e-12)){sing=true;break;}
            swap(A[p],A[r]);for(int i=0;i<ne;i++)if(i!=p){D z=A[i][p]/A[p][p];for(int j=p;j<=ne;j++)A[i][j]-=z*A[p][j];}}
          if(sing)break;D y[4],nr=0;for(int i=0;i<ne;i++){y[i]=A[i][ne]/A[i][i];nr=max(nr,fabs(y[i]));}for(int i=0;i<ne;i++)y[i]/=nr;
          I s=pt(0);for(int i=0;i<ne;i++)s=s+pt(y[i])*Z[i].v;
          for(int d=0;d<4;d++){I z=pt(0);for(int i=0;i<ne;i++)z=z+pt(y[i])*E[i].d[d];s=s+z*H[d];}
          D w=max(s.a,-s.b);if(w>0){ok=true;mm=min(mm,w);}}
        if(ok){leaf[2]++;continue;}}
    }else{for(int d=0;d<2;d++)sc[d]=B.a[d]>0?.3*(B.b[d]-B.a[d])/B.b[d]:pow(B.b[d],.2);
      sc[2]=B.b[2]-B.a[2];sc[3]=(B.b[3]-B.a[3])/B.a[3];}
    if(!k3)sc[1]=0;
    int x=max_element(sc,sc+4)-sc;D s=c[x];
    if(x<2){if(B.a[x]==0)s=B.b[x]>.9?.25:B.b[x]/8;else if(B.b[x]>2*B.a[x])s=sqrt(B.a[x]*B.b[x]);}
    if(!(s>B.a[x]&&s<B.b[x])||B.b[x]<1e-200||B.b[x]-B.a[x]<1e-9*B.b[x]){printf("(%d,%d,%d) %c STUCK t %.8g u %.8g q %.8g x %.8g dim %d boxes %ld\n",m[0],m[1],m[2],ch,B.a[0],B.a[1],B.a[2],B.a[3],x,tot);return 1;}
    Box Q=B;B.b[x]=s;Q.a[x]=s;st.push_back(B);st.push_back(Q);}
  printf("(%d,%d,%d) %c q[%s,%s] x[%s,%s] EXCLUDED boxes %ld leaves naive %ld mvt %ld comb %ld min margin %.2e\n",m[0],m[1],m[2],ch,v[5],v[6],v[7],v[8],tot,leaf[0],leaf[1],leaf[2],mm);}
