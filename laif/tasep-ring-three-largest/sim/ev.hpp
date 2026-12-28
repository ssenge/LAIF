#include "alg.hpp"
#include <sstream>
// "3+a b+c ..." : a product is a string of tokens separated by blanks; token = var letter? hole digit: "2" = T_2, "t2" = t+T_2, "u2" = u+T_2, "t" = t
extern int M0; // number of letters of the base word; t = var(M0+1), u = var(M0+2)
inline Fn scal(int v,Fn f){return [=](const Wd&z,const H&h){P r;add(r,f(z,h),var(v));return r;};}
inline Fn prod(const string&s){vector<string> k;istringstream is(s);string x;while(is>>x)k.push_back(x);Fn f=[](const Wd&z,const H&){return A[M0](z);};
 for(int i=k.size()-1;i>=0;i--){string q=k[i];if(isdigit(q[0]))f=mv(q[0]-'1',f);else{int v=q[0]=='t'?M0+1:M0+2;f=q.size()==1?scal(v,f):pl(scal(v,f),mv(q[1]-'1',f));}}return f;}
// "p1 | p2 - q1 | q2": sum of products minus sum of products
inline Fn ex(const string&s){Fn f=[](const Wd&,const H&){return P{};};int sg=1;string cur;auto fl=[&]{if(cur.find_first_not_of(' ')!=string::npos)f=pl(f,prod(cur),sg);cur="";};for(char c:s){if(c=='|')fl();else if(c=='-'){fl();sg=-1;}else cur+=c;}fl();return f;}
