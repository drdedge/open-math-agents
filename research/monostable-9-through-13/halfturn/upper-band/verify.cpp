#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
using I=long long;
using namespace std;
constexpr I Q=1000000;
constexpr int DEG=4, FULL=720;
I cn[FULL+1],cx[FULL+1];
bool full_band=false;
I global_floor=350000;
bool extra_shallow=false;
I up(I a,I b){assert(b>0);return a>=0?(a+b-1)/b:a/b;}
I dn(I a,I b){return -up(-a,b);}
I mu(I a,I b){return up(a*b,Q);}
I ml(I a,I b){return dn(a*b,Q);}
I du(I a,I b){return up(a*Q,b);}
I dl(I a,I b){return dn(a*Q,b);}
struct Row{I U,V,c,sh,sl,neg,hs;};
constexpr int NS=80, NT=3;
struct Data{vector<Row> row[5];};
Data build(int a4,int b4,int inc,int a2=0,int b2=720){
 Data data;
 for(int i=1;i<=5;i++){
  int lo=i==4?a4:i==2?a2:0,hi=i==4?b4:i==2?b2:FULL;
  for(int t=lo;t<hi;t+=inc){
   int u=min(t+inc,hi);
   vector<array<int,3>> knots={{0,0,0},{i,t,u},{6,FULL,FULL}};
   if(i!=4)knots.push_back({4,a4,b4});
   if(i!=2 && (a2>0 || b2<FULL))knots.push_back({2,a2,b2});
   sort(knots.begin(),knots.end());
   I U=Q,V=Q;bool ok=true;
   for(int k=1;k<(int)knots.size();k++){
    int a=knots[k-1][0],b=knots[k][0],len=b-a;
    // log(cos) is concave. Bound a whole segment by cos(lower mean increment)^length.
    int diff=max(0,knots[k][1]-knots[k-1][2]);
    if(full_band)diff=max(diff,knots[k-1][1]-knots[k][2]);
    if((!full_band && knots[k][2]<knots[k-1][1]) || diff>65*DEG*len){ok=false;break;}
    I cosine=cx[diff/len];for(int j=0;j<len;j++)(b<=i?U:V)=mu(b<=i?U:V,cosine);
   }
   if(!ok || mu(U,V)<global_floor)continue;
   I sh=cx[max({0,360-u,t-360})],sl=min(cn[abs(360-t)],cn[abs(360-u)]);
   // Upper/lower bounds on horizontal sine, axial cosine, and negative axial component.
   I c=cn[u];data.row[i-1].push_back({U,V,c,sh,sl,mu(U,max(0LL,-c)),mu(U,sh)});
  }
 }
 return data;
}
// At negative heights the extra side orbits can shrink the inscribed disk.
constexpr int height_grid=100;
I shallow_radius[301];
void make_shallow_radii(){
 for(int j=0;j<=300;j++){
  shallow_radius[j]=1000*Q;
  for(int a=0;a<FULL;a++){
   I cosine=cx[a/3];
   I norm=mu(mu(cosine,cosine),cosine);
   I c=cn[a+1], sine=cx[max({0,360-a-1,a-360})];
   I numerator=dl(Q,norm)+dn(c*(c<0?j+1:j),height_grid);
   shallow_radius[j]=min(shallow_radius[j],dl(max(0LL,numerator),sine));
  }
 }
}
I prove(const Data&dat,I DL,I DH){
 I E=0;
 for(int i=0;i<5;i++){
   bool possible=false;
   for(auto r:dat.row[i])if(mu(r.U,r.V)>=DL){possible=true;if(i<4)E=max(E,r.neg);}
   if(!possible)return 9*Q;
 }
 if(extra_shallow)E=max(E,Q/4);
 E=min(E,346600LL); // cos(36 degrees)^5 < 0.3466, independently checked below.
 if(!full_band)assert(E<DL);
 I ed=min(Q,du(E,DL));I neg[NS];for(auto &r:neg)r=1000*Q;
 I W[NT],wt[NT],tg[NT],tl[NT];for(auto &r:W)r=1000000000000LL;
 for(int k=0;k<NT;k++){
   // Weighted integral of t(1+DH*t), and its t centroid, on [k/n,(k+1)/n].
   I a=k,b=k+1,n=NT, d2=b*b-a*a,d3=b*b*b-a*a*a,d4=b*b*b*b-a*a*a*a;
   I A=3*n*d2*Q+2*DH*d3;
   wt[k]=up(A,6*n*n*n);
   I B=4*n*d3*Q+3*DH*d4;
   tl[k]=dn(B*Q,2*n*A);tg[k]=up(B*Q,2*n*A);
 }
 for(int i=0;i<5;i++){
   I wi[NT]={};bool any=false;
   for(auto r:dat.row[i])if(mu(r.U,r.V)>=DL){
    any=true;I ir=dl(Q,r.U),e1=min(ed,du(r.neg,DL));
    for(int j=0;j<NS;j++){
     I a=dn(j*Q,NS),b=up((j+1)*Q,NS),lo;
     if(i<4){
      I step=dn(r.c*(r.c<0?b:a),r.c<0?DL:DH);
      lo=max(dl(max(0LL,ir+step),r.sh),dl(Q-mu(e1,b),r.hs));
     }else lo=dl(Q-b,r.hs);
     neg[j]=min(neg[j],lo);
    }
    if(i<4)for(int k=0;k<NT;k++){
      I v=r.sl<=0?1000000000000LL:du(du(r.V,DL)-ml(r.c,r.c<0?tg[k]:tl[k]),r.sl);
      wi[k]=max(wi[k],v);
    }
   }
   if(!any)return 9*Q;
   if(i<4)for(int k=0;k<NT;k++)W[k]=min(W[k],wi[k]);
 }
 if(extra_shallow){
  for(int j=0;j<NS;j++){
   int low=j*Q*height_grid/(NS*DH);
   int high=min(300LL,up((j+1)*Q*height_grid,NS*DL));
   for(int k=low;k<=high;k++)neg[j]=min(neg[j],shallow_radius[k]);
  }
 }
 I total=0;
 for(int j=0;j<NS;j++){
   I s=up((j+1)*Q,NS);I den=0;
   if(mu(ed,s)>=Q)continue; // Zero is a lower bound for this last nonnegative integral.
   for(int k=0;k<NT;k++){
     I g=du(Q+mu(E,tg[k]),Q-mu(ed,s));
     // The clipped-area perspective is g - max(0,g-z)^2/g, z=W/R.
     I f=g;
     if(neg[j]>0){
       I z=W[k]>1000*Q?g:du(W[k],neg[j]);
       if(z<g){I d=g-z;f=g-(I)((__int128)d*d/g);}
     }
     den+=mu(wt[k],f);
   }
   I m=dn(Q*(3*(2*j+1)*NS-2*(3*j*j+3*j+1)),6LL*NS*NS*NS);
   total+=dl(m,den);
 }
 return dl(total,mu(DH,DH));
}
long long nodes=0,fails=0,leaves=0;I worst=10*Q;
bool second(int a,int b,I d,I e,int l,int h){
 ++nodes;
 auto data=build(a,b,2,l,h);I bound=prove(data,d,e);
 if(bound>Q){++leaves;worst=min(worst,bound);return true;}
 if(h-l<=2)return false;
 int m=(l+h)/2;return second(a,b,d,e,l,m)&&second(a,b,d,e,m,h);
}
void visit(int a,int b,I d,I e,int level){
 ++nodes;
 // Build envelopes at unit quarter degree. Resolve theta4 itself inside the current box.
 Data data=build(a,b,1);I bound=prove(data,d,e);
 if(bound>Q){++leaves;worst=min(worst,bound);return;}
 if(b-a<=12&&e-d<=4500 && second(a,b,d,e,0,720))return;
 if(b-a<=1 && e-d<=800){++fails;if(fails<=8)cout<<"unresolved "<<a<<" "<<b<<" "<<d<<" "<<e<<" "<<bound<<endl;return;}
 if(((b-a)*250>(e-d)/2 && b-a>1) || e-d<=800){
   int m=(a+b)/2;visit(a,m,d,e,level+1);visit(m,b,d,e,level+1);
 }else{I f=(d+e)/2;visit(a,b,d,f,level+1);visit(a,b,f,e,level+1);}
}
int main(int argc,char** argv){
 assert(argc==2);extra_shallow=string(argv[1])=="shallow";full_band=extra_shallow || string(argv[1])=="full";
 assert(full_band || string(argv[1])=="upper");if(full_band)global_floor=333333;
 for(int i=0;i<=720;i++)cin>>cn[i]>>cx[i];assert(cin);
 I C=Q;for(int i=0;i<5;i++)C=mu(C,cx[144]);assert(C<=346600);
 I end=cx[65*DEG];for(int i=0;i<5;i++)end=mu(end,cx[23*DEG]);assert(3*end<Q);
 if(extra_shallow)make_shallow_radii();
 visit(0,720,global_floor,421875,0);
 assert(fails==0 && worst>Q);
 cout<<argv[1]<<" nodes "<<nodes<<" certified "<<leaves<<" unresolved "<<fails<<" worst "<<worst<<endl;
}
