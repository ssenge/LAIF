// Exact value of deterministic paging with deadlines: energy game over work functions.
// usage: game k n G mode(U|L) tighten(0|1|2) dump(0|1|2) maxstates    tighten 2 = no tightening and every hole is requested at once
// tighten 3 = non-clairvoyant (any pending request may expire next), 4 = the same and every hole is requested at once
// dump 2 = only the states reachable under the solved side's best strategy
// U: ghosts (requests served online, still open for OPT) beyond G are forgotten  -> feasible ratio is a valid upper bound.
// L: ghosts beyond G are forced on OPT at once                                  -> feasible ratio is a valid lower bound.
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned char> VB;
int k,n,G,tighten_,dump; bool nc; char mode_; size_t maxN;
vector<int> cfg; vector<int> cid; vector<vector<int>> nb;
struct Perm{ vector<int> p, c; };
vector<vector<Perm>> perms; // perms[a]: permutations sending cache a to {0..k-1}
struct St{ vector<int> pg; vector<int> gh; VB W; int a; }; // W[c<<m|mask]
const int INFW=100;
void closeW(St&s){
  int m=s.pg.size(), M=1<<m, C=cfg.size(); vector<int> bits(C,0);
  for(int c=0;c<C;c++) for(int i=0;i<m;i++) if(cfg[c]>>s.pg[i]&1) bits[c]|=1<<i;
  bool ch=true;
  while(ch){ ch=false;
    for(int c=0;c<C;c++) for(int S=M-1;S>=0;S--){
      int b=S&~bits[c], v=s.W[c<<m|S];
      v=min(v,(int)s.W[c<<m|b]);
      for(int d:nb[c]) v=min(v,s.W[d<<m|b]+1);
      if(S+1<=M-1) for(int i=0;i<m;i++) if(!(S>>i&1)) v=min(v,(int)s.W[c<<m|S|1<<i]);
      if(v<s.W[c<<m|S]){ s.W[c<<m|S]=v; ch=true; } } }
}
// remove request i: force=true keeps only schedules that served it, force=false forgets it
void removeReq(St&s,int i,bool force){
  int m=s.pg.size(), C=cfg.size(); VB W(C<<(m-1));
  for(int c=0;c<C;c++) for(int S=0;S<(1<<(m-1));S++){
    int T=(S&((1<<i)-1))|((S>>i)<<(i+1)); if(force) T|=1<<i; W[c<<(m-1)|S]=s.W[c<<m|T]; }
  s.W=W; s.pg.erase(s.pg.begin()+i); s.gh.erase(s.gh.begin()+i);
}
void insertReq(St&s,int p,int j){
  int m=s.pg.size(), C=cfg.size(); VB W(C<<(m+1));
  for(int c=0;c<C;c++) for(int S=0;S<(2<<m);S++){
    int T=(S&((1<<j)-1))|((S>>(j+1))<<j); bool r=S>>j&1;
    W[c<<(m+1)|S]=(!r||(cfg[c]>>p&1))?s.W[c<<m|T]:INFW; }
  s.W=W; s.pg.insert(s.pg.begin()+j,p); s.gh.insert(s.gh.begin()+j,0); closeW(s);
}
int normalise(St&s){ int m=s.W.empty()?0:*min_element(s.W.begin(),s.W.end()); for(auto&x:s.W) x-=m; return m; }
string canon(const St&s){
  if(nc){ int m=s.pg.size(), C=cfg.size(); string best;
    for(auto&P:perms[s.a]){ vector<int> o(m); iota(o.begin(),o.end(),0); stable_sort(o.begin(),o.end(),[&](int a,int b){return P.p[s.pg[a]]<P.p[s.pg[b]];});
      string t; t.push_back((char)m); for(int i:o) t.push_back((char)(P.p[s.pg[i]]|(s.gh[i]<<6)));
      if(!best.empty()&&best.compare(0,m+1,t)<0) continue;
      vector<int> mp(1<<m,0); for(int S=0;S<(1<<m);S++) for(int i=0;i<m;i++) if(S>>o[i]&1) mp[S]|=1<<i;
      size_t h=t.size(); t.resize(h+((size_t)C<<m));
      for(int c=0;c<C;c++) for(int S=0;S<(1<<m);S++) t[h+((size_t)P.c[c]<<m|mp[S])]=s.W[c<<m|S];
      if(best.empty()||t<best) best=t; }
    return best; }
  int m=s.pg.size(), C=cfg.size(); string best;
  string bp; vector<const Perm*> good;
  for(auto&P:perms[s.a]){ string t; for(int i=0;i<m;i++) t.push_back((char)(P.p[s.pg[i]]|(s.gh[i]<<6)));
    if(good.empty()||t<bp){ bp=t; good.clear(); } if(t==bp) good.push_back(&P); }
  for(auto*Q:good){ auto&P=*Q; string t; t.push_back((char)m);
    for(int i=0;i<m;i++) t.push_back((char)(P.p[s.pg[i]]|(s.gh[i]<<6)));
    size_t h=t.size(); t.resize(h+((size_t)C<<m));
    for(int c=0;c<C;c++) for(int S=0;S<(1<<m);S++) t[h+((size_t)P.c[c]<<m|S)]=s.W[c<<m|S];
    if(best.empty()||t<best) best=t; }
  return best;
}
St decode(const string&t){ St s; int m=t[0]; for(int i=0;i<m;i++){ s.pg.push_back(t[1+i]&63); s.gh.push_back(t[1+i]>>6&1);}
  s.W.assign(t.begin()+1+m,t.end()); s.a=cid[(1<<k)-1]; return s; }
struct Opt{ int cost,dw,to; };
unordered_map<string,int> id; vector<const string*> keys;
int getId(const St&s){ string c=canon(s); auto it=id.emplace(c,(int)id.size()); if(it.second) keys.push_back(&it.first->first); return it.first->second; }
vector<Opt> opts; vector<unsigned> os; vector<unsigned> as; vector<string> lab; // options of action a: os[a]..os[a+1]; actions of u: as[u]..as[u+1]
int ghosts(const St&s){ int g=0; for(int x:s.gh) g+=x; return g; }
void expand(int u){
  St s=decode(*keys[u]); int m=s.pg.size(); vector<vector<Opt>> A; vector<string> L; bool allreq=true;
  for(int p=k;p<n;p++){ int own=-1; for(int i=0;i<m;i++) if(s.pg[i]==p&&!s.gh[i]) own=i;
    if(own>=0&&tighten_!=1) continue; if((tighten_==2||tighten_==4)&&!allreq) break; allreq=false;
    if(nc){ St t=s; int j=0; while(j<m&&t.pg[j]<=p) j++; insertReq(t,p,j); A.push_back(vector<Opt>(1,Opt{0,0,getId(t)})); if(dump) L.push_back("req "+to_string(p)); continue; }
    int last=own>=0?own-1:m;
    for(int j=0;j<=last;j++){ St t=s; for(int i=m-1;i>=j;i--) if(t.pg[i]==p) removeReq(t,i,false);
      insertReq(t,p,j); A.push_back(vector<Opt>(1,Opt{0,0,getId(t)})); if(dump) L.push_back("req "+to_string(p)+" at "+to_string(j)); } }
  int m0=m; if(m&&((tighten_!=2&&tighten_!=4)||allreq)) for(int e=0;e<(nc?m0:1);e++){ int p=s.pg[e]; bool g=s.gh[e]; St t=s; removeReq(t,e,true);
    if(!g) for(int i=(int)t.pg.size()-1;i>=0;i--) if(t.pg[i]==p) removeReq(t,i,false);
    int dw=normalise(t); m=t.pg.size();
    if(g){ A.push_back(vector<Opt>(1,Opt{0,dw,getId(t)})); if(dump) L.push_back("ghost expires"); }
    else { vector<Opt> O; vector<int> pend; for(int i=0;i<m;i++) if(!t.gh[i]) pend.push_back(i);
      for(int T=0;T<(1<<pend.size());T++) for(int x=0;x<k;x++){
        St v=t; for(size_t i=0;i<pend.size();i++) if(T>>i&1) v.gh[pend[i]]=1;
        v.a=cid[(((1<<k)-1)&~(1<<x))|1<<p]; int dd=dw;
        while(ghosts(v)>G){ int i;
          if(mode_=='U'){ i=(int)v.pg.size()-1; while(!v.gh[i]) i--; removeReq(v,i,false); }
          else { i=0; while(!v.gh[i]) i++; removeReq(v,i,true); }
          dd+=normalise(v); }
        O.push_back({1+__builtin_popcount(T),dd,getId(v)}); }
      A.push_back(O); if(dump) L.push_back("expire "+to_string(p)); } }
  for(size_t i=0;i<A.size();i++){ for(auto&o:A[i]) opts.push_back(o); os.push_back(opts.size()); if(dump) lab.push_back(L[i]); }
  as.push_back(os.size()-1);
}
// upper: least V with V >= every action's best answer; adv: least Z with Z >= best action's worst answer
vector<int> solve(int p,int q,bool upper,int cap,bool&ok){
  int N=as.size()-1; vector<int> V(N,0); bool ch=true; int sweeps=0;
  while(ch){ ch=false; sweeps++;
    for(int u=N-1;u>=0;u--){ if(V[u]>=cap) continue; int best=upper?0:cap;
      for(unsigned a=as[u];a<as[u+1];a++){ int r=upper?cap:0; for(unsigned e=os[a];e<os[a+1];e++){ Opt&o=opts[e]; int w=q*o.cost-p*o.dw; int z=V[o.to]>=cap?cap:max(0,(upper?w:-w)+V[o.to]);
          r=upper?min(r,z):max(r,z);} best=upper?max(best,r):min(best,r); }
      if(best>V[u]){ V[u]=min(best,cap); ch=true; } }
    if(V[0]>=cap) break; }
  ok=V[0]<cap; return V;
}
int main(int c,char**v){
  k=atoi(v[1]);n=atoi(v[2]);G=atoi(v[3]);mode_=v[4][0];tighten_=atoi(v[5]);dump=atoi(v[6]); nc=tighten_>=3;maxN=atoll(v[7]);
  cid.assign(1<<n,-1); for(int m=0;m<(1<<n);m++) if(__builtin_popcount(m)==k){ cid[m]=cfg.size(); cfg.push_back(m);}
  int C=cfg.size(); nb.resize(C); for(int a=0;a<C;a++) for(int b=0;b<C;b++) if(__builtin_popcount(cfg[a]&~cfg[b])==1) nb[a].push_back(b);
  perms.resize(C); vector<int> P(n); iota(P.begin(),P.end(),0);
  do{ Perm q; q.p=P; for(int a=0;a<C;a++){ int m=0; for(int i=0;i<n;i++) if(cfg[a]>>i&1) m|=1<<P[i]; q.c.push_back(cid[m]); }
    for(int a=0;a<C;a++) if(cfg[q.c[a]]==(1<<k)-1) perms[a].push_back(q); }while(next_permutation(P.begin(),P.end()));
  os.push_back(0); as.push_back(0);
  St s; s.a=cid[(1<<k)-1]; s.W.resize(C); for(int a=0;a<C;a++) s.W[a]=k-__builtin_popcount(cfg[a]&((1<<k)-1)); getId(s);
  for(size_t u=0;u<keys.size();u++){ expand(u); if(keys.size()>maxN){ printf("k%d n%d G%d %c t%d TOO MANY states >%zu (expanded %zu)\n",k,n,G,mode_,tighten_,maxN,u); return 0; } }
  vector<pair<int,int>> F; for(int q=1;q<=24;q++) for(int p=(k-1)*q;p<=(k+2)*q;p++) if(p>0&&__gcd(p,q)==1) F.push_back({p,q});
  sort(F.begin(),F.end(),[](auto a,auto b){return a.first*b.second<b.first*a.second;});
  bool upper=mode_=='U'; int lo=0,hi=F.size()-1; // U: smallest feasible, L: largest feasible
  bool ok; solve(F[upper?hi:lo].first,F[upper?hi:lo].second,upper,60*16,ok);
  if(!ok){ printf("k%d n%d G%d %c t%d N%zu end point infeasible\n",k,n,G,mode_,tighten_,keys.size()); return 0; }
  while(lo<hi){ int mid=upper?(lo+hi)/2:(lo+hi+1)/2; solve(F[mid].first,F[mid].second,upper,60*F[mid].second,ok);
    if(upper){ if(ok) hi=mid; else lo=mid+1; } else { if(ok) lo=mid; else hi=mid-1; } }
  printf("k%d n%d G%d %c t%d N%zu best %d/%d\n",k,n,G,mode_,tighten_,keys.size(),F[lo].first,F[lo].second); fflush(stdout);
  if(dump){ int p=F[lo].first,q=F[lo].second; auto V=solve(p,q,upper,60*q,ok); int N=as.size()-1;
    vector<char> seen(N,dump==1); vector<int> todo; if(dump==2){ todo.push_back(0); seen[0]=1; }
    auto val=[&](unsigned a){ int r=upper?1<<28:0; for(unsigned e=os[a];e<os[a+1];e++){ int w=q*opts[e].cost-p*opts[e].dw, z=max(0,(upper?w:-w)+V[opts[e].to]); r=upper?min(r,z):max(r,z);} return r; };
    if(dump==2) for(size_t i=0;i<todo.size();i++){ int u=todo[i]; if(!upper){ unsigned b=as[u]; for(unsigned a=as[u];a<as[u+1];a++) if(val(a)<val(b)) b=a;
          for(unsigned e=os[b];e<os[b+1];e++) if(!seen[opts[e].to]){ seen[opts[e].to]=1; todo.push_back(opts[e].to);} }
        else for(unsigned a=as[u];a<as[u+1];a++){ unsigned b=os[a]; for(unsigned e=os[a];e<os[a+1];e++) if((q*opts[e].cost-p*opts[e].dw)+V[opts[e].to]<(q*opts[b].cost-p*opts[b].dw)+V[opts[b].to]) b=e;
          if(!seen[opts[b].to]){ seen[opts[b].to]=1; todo.push_back(opts[b].to);} } }
    for(int u=0;u<N;u++) if(seen[u]){ St t=decode(*keys[u]); int m=t.pg.size(); printf("S%d V%d req[",u,V[u]);
      for(int i=0;i<m;i++) printf("%d%s ",t.pg[i],t.gh[i]?"g":""); printf("] W ");
      for(int S=0;S<(1<<m);S++){ for(int a=0;a<C;a++) printf("%d",t.W[a<<m|S]); printf(" "); } printf("\n");
      unsigned b=as[u]; for(unsigned a=as[u];a<as[u+1];a++) if(val(a)<val(b)) b=a;
      for(unsigned a=as[u];a<as[u+1];a++) if(upper||dump==1||a==b){ printf("   %s:",lab[a].c_str()); for(unsigned e=os[a];e<os[a+1];e++) printf(" (c%d w%d S%d V%d)",opts[e].cost,opts[e].dw,opts[e].to,V[opts[e].to]); printf("\n"); } } }
}
