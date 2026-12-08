// Integer certificate. Angles are in quarter degrees; trig bounds come from driver.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <map>
using I=long long;
using Box=std::array<int,5>;
constexpr I Q=1000000;
constexpr int N=40;
int bound=7,divider=20,reciprocal=3*Q; int extra=3,mask,grand;I radial[3*N];
I clo[721], chi[721], nodes=0,moments=0,products=0,sums=0;
I ceildiv(I x,I y){return (x+y-1)/y;} // nonnegative throughout
using Radii=std::array<I,3*N>;
std::map<std::array<I,4>,Radii> cache;
const Radii& descendants(int depth,int a,int b,I u){
 // Quantize outwards before caching a two-step descendant envelope.
 a=(a/8)*8;b=std::min(720,((b+7)/8)*8);
 u=(u/20000)*20000;
 std::array<I,4> key={depth,a,b,u};auto found=cache.find(key);
 if(found!=cache.end())return found->second;
 Radii radii;radii.fill(10*Q);
 for(int k=0;k<720;k++){
  I gap=std::max({0,a-(k+1),k-b});
  I cp=std::max(0LL,chi[gap/2]);if(!cp)continue;
  I cg=std::max(0LL,chi[k/(depth+2)]),norm=Q;
  for(int j=0;j<depth+2;j++)norm=ceildiv(norm*cg,Q);
  if(!norm)continue;
  I inv=std::min(10*Q,std::max({Q*Q/norm,(-chi[k])*divider/bound,(I)((__int128)u*Q*Q/(cp*cp))}));
  I sh=chi[std::max({0,360-k-1,k-360})],cc=clo[k+1];
  for(int j=0;j<3*N;j++)radii[j]=std::min(radii[j],std::max(0LL,N*inv+std::min(cc*j,cc*(j+1)))*Q/(N*sh));
 }
 return cache.emplace(key,radii).first->second;
}
void visit(Box l, Box h){
 ++nodes;
 for(int i=0;i<5;i++){
  l[i]=std::max(l[i],720-std::accumulate(h.begin(),h.end(),0)+h[i]);
  h[i]=std::min(h[i],720-std::accumulate(l.begin(),l.end(),0)+l[i]);
  if(l[i]>h[i]){++sums;return;}
 }
 I prefix=Q,suffix[5],v=reciprocal;
 for(int i=4;i>=0;--i){suffix[i]=v;v=ceildiv(v*chi[l[i]],Q);}
 if(v<Q){++products;return;}
 I lower[3*N],upper[N],xhi=0, second=Q;
 I pos=0; int lsum=0,hsum=0,ltot=std::accumulate(l.begin(),l.end(),0),htot=std::accumulate(h.begin(),h.end(),0);
 for(int i=0;i<4;i++){
  lsum+=l[i];hsum+=h[i];
  int a=std::max(lsum,720-htot+hsum),b=std::min(hsum,720-ltot+lsum);
  I sh=chi[std::max({0,360-b,a-360})],sl=std::min(clo[std::abs(360-a)],clo[std::abs(360-b)]);
  I c=clo[b];prefix=ceildiv(prefix*chi[l[i]],Q);
  I u=Q*Q/prefix;assert(u>0 && u<=4*Q);
  if(i==3)second=(extra<=3&&mask==0&&grand==0)?Q/4:std::min<I>(Q*7/20,std::max<I>(Q/4,ceildiv(std::max<I>(0,-c)*prefix,Q)));
  const Radii* desc=(grand==(i+1))?&descendants(i+1,a,b,u):nullptr;
  for(int j=0;j<3*N;j++){
   I numerator=N*u+std::min(c*j,c*(j+1));
   I radius=std::max(0LL,numerator)*Q/(N*sh);
   lower[j]=std::min(i?lower[j]:radial[j],radius);
   if(desc)lower[j]=std::min(lower[j],(*desc)[j]);
   if(mask & (1<<(i+1))){
    I B=2*N*u+std::min(c*j,c*(j+1)), t=(j+1)*Q;
    I sibling;
    // Multiply in 128-bit below to avoid overflow in the numerator.
    sibling=(B<=t)?0:(I)((__int128)(B*B-t*t)*Q/(N*B*(Q+sh)));
    if(i==3){
     sibling=std::max(sibling,2*std::max(0LL,numerator)*Q/(N*(Q+sh)));
     if(c<0)sibling=std::max(sibling,std::min(radius,j*sl*Q/(N*(-c))));
    }
    lower[j]=std::min(lower[j],sibling);
   }
   if(i==0&&j<N){
    I vn=N*suffix[i]-std::min(c*j,c*(j+1));
    assert(vn>=0&&sl>0);
    upper[j]=2*ceildiv(vn*Q,N*sl);
    if(j==0)xhi=2*ceildiv(suffix[i]*Q,sl);
    pos+=(2*j+1)*ceildiv(vn*Q,N*sl)*(divider*N+bound*(j+1));
   }
  }
 }
 I neg=0;
 for(int j=0;j<3*N;j++)neg+=(2*j+1)*lower[j]*std::max(0,divider*N-bound*(j+1));
 if(neg>2*pos){++moments;return;}
 if(l[0]+25>=h[0] && xhi>=lower[0]){
  bool all=true;
  constexpr I bins=16;
  for(I bin=0;bin<bins&&all;bin++){
   I xl=lower[0]+(xhi-lower[0])*bin/bins;
   I xr=lower[0]+ceildiv((xhi-lower[0])*(bin+1),bins);
   I plus=0, minus=0;
   for(I j=0;j<3*N;j++){
    I z=j+1;
    I dn=std::max<I>(0,divider*N-bound*z);
    I en=std::max<I>(0,N*Q-second*z);
    I basal=xl*en/(N*Q);
    minus+=(2*j+1)*dn*std::max(lower[j],basal);
    if(j<N){
     I ep=N*Q+second*z;
     plus+=(2*j+1)*(divider*N+bound*z)*std::min(upper[j],ceildiv(xr*ep,N*Q));
    }
   }
   all=minus>plus;
  }
  if(all){++moments;return;}
 }
 int i=0;
 for(int k=1;k<5;k++)if(h[k]-l[k]>h[i]-l[i])i=k;
 if(h[i]-l[i]<=1){
  std::cerr<<"unresolved box";for(int k=0;k<5;k++)std::cerr<<" "<<l[k]<<","<<h[k];std::cerr<<"\n";std::exit(1);
 }
 int m=(h[i]+l[i])/2;Box hl=h,lr=l;hl[i]=lr[i]=m;
 visit(l,hl);visit(lr,h);
}
int main(int argc,char** argv){
 assert(argc==3);mask=std::stoi(argv[1]);grand=std::stoi(argv[2]);assert(extra==3 && (mask&~24)==0 && grand>=0 && grand<=4);
 for(int i=0;i<=720;i++)std::cin>>clo[i]>>chi[i];
 assert(std::cin&&chi[0]==Q);
 for(int j=0;j<3*N;j++)radial[j]=10*Q;
 for(int k=0;k<720;k++){
  I cosmax=std::max(0LL,chi[k/extra]),norm=Q;
  for(int i=0;i<extra;i++) norm=ceildiv(norm*cosmax,Q);
  if(norm==0)continue;
  I inv=std::min(10*Q,std::max(Q*Q/norm,(-chi[k])*divider/bound));
  I sinmax=chi[std::max({0,360-k-1,k-360})],cl=clo[k+1];
  for(int j=0;j<3*N;j++){
   I v=std::max(0LL,N*inv+std::min(cl*j,cl*(j+1)))*Q/(N*sinmax);
   radial[j]=std::min(radial[j],v);
  }
 }
 visit({60,60,60,60,60},{220,220,220,220,220});
 std::cout<<"nodes "<<nodes<<" moments "<<moments<<" products "<<products<<" sums "<<sums<<"\n";
}
