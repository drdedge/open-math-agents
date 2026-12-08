#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using I=long long;constexpr int Q=1000000,N=720,K=40;
int maxdepth;
std::array<I,N+1> cl,ch;I links[N][N],cap[N];I ceildiv(I x,I y){return (x+y-1)/y;}
bool impossible(int j,I w){
 for(int a=0;a<N;a++){
  I sl=std::min(cl[std::abs(360-a)],cl[std::abs(359-a)]);
  I low=w*sl*K+std::min(cl[a+1]*j,cl[a+1]*(j+1))*Q;
  cap[a]=low>0?std::min<I>(Q,(I)(((__int128)K*Q*Q*Q+low-1)/low)):Q;
 }
 std::array<I,N> u,p;
 for(int a=0;a<N;a++)u[a]=std::min(cap[a],std::max<I>(0,ch[a]));
 for(int h=2;h<=maxdepth;h++){
  for(int a=0;a<N;a++){
   I upper=0;
   for(int b=0;b<N;b++)upper=std::max(upper,u[b]*links[a][b]);
   p[a]=ceildiv(upper,Q);
   if(3*p[a]*std::max<I>(0,-cl[a+1])>=I(Q)*Q)return false;
  }
  for(int a=0;a<N;a++)u[a]=std::min(p[a],cap[a]);
 }
 return true;
}
int main(int argc,char**argv){
 assert(argc==2);maxdepth=std::stoi(argv[1]);assert(maxdepth==5||maxdepth==6);
 for(int a=0;a<=N;a++)std::cin>>cl[a]>>ch[a];assert(std::cin);
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)links[a][b]=std::max<I>(0,ch[std::max(0,std::abs(a-b)-1)]);
 for(int j=0;j<K;j++){
  I l=0,h=4*Q;assert(impossible(j,h));
  while(h-l>500){I m=(h+l)/2;if(impossible(j,m))h=m;else l=m;}
  std::cout<<h<<'\n';
 }
}
