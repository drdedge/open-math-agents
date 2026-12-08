#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
using I=long long;
constexpr int A=5760,G=4000,N=4000,Q=1000000;
int lower_cos[A+1],upper_cos[A+1];
int lower_side[4][2*G+1], upper_side[4][2*G+1];
I ceildiv(I x,I y){return x>=0?(x+y-1)/y:x/y;}
I floordiv(I x,I y){return -ceildiv(-x,y);}
I power_upper(int c,int n){I u=Q;while(n-->0)u=ceildiv(u*max(0,c),Q);return u;}
void envelope(int d){
 int m=5-d;
 for(int i=0;i<A;i++){
  int c=lower_cos[i+1],C=upper_cos[i];
  int u=power_upper(upper_cos[i/d],d),v=power_upper(upper_cos[(A-i-1)/m],m);
  for(int lo=0;lo<u;lo+=Q/N){
   I hi=min(u,lo+Q/N);
   int first=G+floordiv(min((I)lo*c,hi*c)*G,(I)Q*Q);
   int last=G+floordiv(max((I)lo*C,hi*C)*G,(I)Q*Q);
   assert(first>=0 && last<=2*G);
   int h=ceildiv(hi*v,Q);
   lower_side[d][first]=max(lower_side[d][first],h);
   upper_side[d][last]=max(upper_side[d][last],h);
  }
 }
 for(int i=1;i<=2*G;i++)lower_side[d][i]=max(lower_side[d][i],lower_side[d][i-1]);
 for(int i=2*G-1;i>=0;i--)upper_side[d][i]=max(upper_side[d][i],upper_side[d][i+1]);
}
int main(){
 for(int i=0;i<=A;i++)cin>>lower_cos[i]>>upper_cos[i];
 assert(cin && power_upper(upper_cos[A/5],5)<=347000);
 for(int d=1;d<=3;d++)envelope(d);
 for(int a:{1,2,3})for(int b:{5,6,7})for(int swap=0;swap<=1;swap++){
  int worst=0;
  for(int t=0;t<=2*G;t++){
   int u=min(347000,swap?upper_side[a][t]:lower_side[a][t]);
   int v=min(347000,swap?lower_side[b-4][t]:upper_side[b-4][t]);
   worst=max(worst,max(10*u+17*v,7*u+20*v));
  }
  if(worst<9*Q)cout<<(swap?b:a)<<" > "<<(swap?a:b)<<" "<<worst<<" < 9000000\n";
 }
}
