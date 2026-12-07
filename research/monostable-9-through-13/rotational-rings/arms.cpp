// Two independent chains, with opposite first horizontal normals and endpoints reaching -1/3.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using I=long long;
constexpr I Q=1000000;
constexpr int N=256;
struct Profile {int a;I pos;std::array<I,3*N> r;};
I lo[2881],hi[2881];
I ceildiv(I x,I y){return (x+y-1)/y;}
I powup(I x,int k){I v=Q;while(k--)v=ceildiv(v*x,Q);return v;}
void add(std::array<I,3*N>& r,I sh,I c,I mag){
 assert(mag>0); I u=std::min(10*Q,Q*Q/mag);
 for(int j=0;j<3*N;j++){
  I s=N*u+std::min(c*j,c*(j+1));
  r[j]=std::min(r[j],std::max(0LL,s)*Q/(N*sh));
 }
}
int main(){
 for(int k=0;k<=2880;k++)std::cin>>lo[k]>>hi[k];
 assert(std::cin&&hi[0]==Q);
 std::array<I,3*N> universal;
 universal.fill(1000000000LL);
 for(int depth=1;depth<=4;depth++){
  for(int theta=0;theta<std::min(2880,1440*depth);theta++){
   I mag=powup(hi[theta/depth],depth);
   I sh=hi[std::max({0,1440-theta-1,theta-1440})];
   add(universal,sh,lo[theta+1],mag);
  }
 }
 I moment=0;
 for(int j=0;j<3*N;j++)moment+=(2*j+1)*universal[j]*std::max(0,20*N-7*(j+1));
 I denominator=40LL*N*N*N*Q;
 assert(moment>denominator*147/100);
 std::cout<<"universal weighted width lower bound "<<moment<<"/"<<denominator<<"\n";
 std::vector<Profile> profiles;
 for(int a=240;a<880;a++){
  I v=3*powup(hi[(2880-a-1)/4],4);
  if(v*hi[a]<Q*Q)continue;
  Profile p{a,0,{}};p.r.fill(1000000000LL);
  for(int j=0;j<N;j++){
   I u=ceildiv((N*v-lo[a+1]*j)*Q,N*lo[1440-a]);
   p.pos+=(2*j+1)*u*(20*N+7*(j+1));
  }
  add(p.r,hi[1440-a-1],lo[a+1],hi[a]);
  for(int i=2;i<=4;i++)for(int theta=a;theta<2880;theta++){
   int d=std::max(0,(theta-a-1)/(i-1)),f=(2880-theta-1)/(5-i);
   if(d>=1440||f>=1440)continue;
   I mag=ceildiv(hi[a]*powup(hi[d],i-1),Q);
   if(3*mag*powup(hi[f],5-i)<Q*Q)continue;
   I sh=hi[std::max({0,1440-theta-1,theta-1440})];
   add(p.r,sh,lo[theta+1],mag);
  }
  profiles.push_back(p);
 }
 I minpermille=100000, pairs=0;
 for(auto &a:profiles)for(auto &b:profiles){
  I neg=0;
  for(int j=0;j<3*N;j++)neg+=(2*j+1)*std::min(a.r[j],b.r[j])*std::max(0,20*N-7*(j+1));
  I pos=a.pos+b.pos;
  minpermille=std::min(minpermille,1000*(neg/pos)+(1000*(neg%pos))/pos);
  assert(neg>pos);++pairs;
 }
 std::cout<<"profiles "<<profiles.size()<<" pairs "<<pairs<<" minimum ratio permille "<<minpermille<<"\n";
}
