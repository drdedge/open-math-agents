#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using I=long long;using W=__int128;using Five=std::array<int,6>;using V=std::array<I,3>;
constexpr int Q=1024;constexpr I S=1000000;
int axlo[6],axhi[6],bzlo[6],bzhi[6];I nodes=0,leaves=0;
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
struct Line{V n;I h;};
struct Point{V p,lo,hi;I w;};
struct Face{int x,y;std::vector<Point> points;};
W orient(const Point&a,const Point&b,const Point&c,int x,int y){
 return W(a.p[x])*(W(b.p[y])*c.w-W(c.p[y])*b.w)-W(a.p[y])*(W(b.p[x])*c.w-W(c.p[x])*b.w)+W(a.w)*(W(b.p[x])*c.p[y]-W(c.p[x])*b.p[y]);
}
W wedge(const Point&a,const Point&b,const Point&c,bool up){
 W lo=0,hi=0;
 for(int i=0;i<3;i++){
  int j=(i+1)%3,k=(i+2)%3;
  lo+=W(a.lo[i])*b.lo[j]*c.lo[k]-W(a.hi[i])*b.hi[k]*c.hi[j];
  hi+=W(a.hi[i])*b.hi[j]*c.hi[k]-W(a.lo[i])*b.lo[k]*c.lo[j];
 }
 W abs=up?std::max(-lo,hi):std::max(W(0),std::max(lo,-hi));
 return abs*(up?a.hi[2]+b.hi[2]+c.hi[2]:a.lo[2]+b.lo[2]+c.lo[2]);
}
W facet(Face&f,bool up){
 auto& p=f.points;int x=f.x,y=f.y;
 auto cmp=[&](const Point&a,const Point&b){
     W dx=W(a.p[x])*b.w-W(b.p[x])*a.w;
     return dx?dx<0:W(a.p[y])*b.w<W(b.p[y])*a.w;
 };
 std::sort(p.begin(),p.end(),cmp);
 p.erase(std::unique(p.begin(),p.end(),[&](const Point&a,const Point&b){return !cmp(a,b)&&!cmp(b,a);}),p.end());
 if(p.size()<3)return 0;
 std::vector<Point> h;
 for(const Point&a:p){while(h.size()>=2&&orient(h[h.size()-2],h.back(),a,x,y)<=0)h.pop_back();h.push_back(a);}
 size_t lower=h.size();
 for(int i=int(p.size())-2;i>=0;i--){while(h.size()>lower&&orient(h[h.size()-2],h.back(),p[i],x,y)<=0)h.pop_back();h.push_back(p[i]);}
 h.pop_back();W s=0;for(size_t i=1;i+1<h.size();i++)s+=wedge(h[0],h[i],h[i+1],up);return s;
}
W volume(Five lo,Five hi,bool pos,int sy){
 std::vector<Line> rows;std::vector<Face> fs;
 auto add=[&](V n,I h){
    I g=std::gcd(std::gcd(std::gcd(n[0],n[1]),n[2]),h);
    if(g==0)return;
    for(I&v:n)v/=g;
    h/=g;
    for(const auto&r:rows)if(r.n==n&&r.h==h)return;
    rows.push_back({n,h});
    int k=0;for(int j=1;j<3;j++)if(std::abs(n[j])>std::abs(n[k]))k=j;
    fs.push_back({(k+1)%3,(k+2)%3,{}});
 };
 add({-1,0,0},0);add({0,-1,0},0);add({0,0,-1},0);
 add({1,0,0},12);add({0,1,0},12);add({0,0,pos?1:2},pos?1:5);
 for(int i=0;i<6;i++)for(int k:{-1,1}){
    int q=k*sy;
    int a=pos?(k<0?-axhi[i]:axlo[i]):(k<0?-axlo[i]:axhi[i]);
    int b=pos?(q<0?-hi[i]:lo[i]):(q<0?-lo[i]:hi[i]);
    add({a,b,pos?bzlo[i]:-bzlo[i]},Q);
 }
 int n=rows.size();V cache[18][18];
 for(int j=0;j<n;j++)for(int k=0;k<n;k++)cache[j][k]=cross(rows[j].n,rows[k].n);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    V a=cache[j][k],b=cache[k][i],c=cache[i][j];
    I d=dot(rows[i].n,a);if(!d)continue;
    I sign=d>0?1:-1;Point p;p.w=d*sign;
    for(int s=0;s<3;s++)p.p[s]=sign*(rows[i].h*a[s]+rows[j].h*b[s]+rows[k].h*c[s]);
    bool in=true;for(const auto&r:rows)if(dot(r.n,p.p)>r.h*p.w){in=false;break;}
    if(!in)continue;
    for(int s=0;s<3;s++){assert(p.p[s]>=0);p.lo[s]=p.p[s]*S/p.w;p.hi[s]=(p.p[s]*S+p.w-1)/p.w;}
    if(rows[i].h)fs[i].points.push_back(p);
    if(rows[j].h)fs[j].points.push_back(p);
    if(rows[k].h)fs[k].points.push_back(p);
 }
 W ans=0;for(int i=0;i<n;i++)if(rows[i].h)ans+=facet(fs[i],pos);return ans;
}
bool cover(Five lo,Five hi){
 nodes++;W u=volume(lo,hi,true,1)+volume(lo,hi,true,-1),l=volume(lo,hi,false,1)+volume(lo,hi,false,-1);
 if(u<l){leaves++;return true;}
 int j=0;for(int k=1;k<6;k++)if(hi[k]-lo[k]>hi[j]-lo[j])j=k;
 if(hi[j]-lo[j]<=1){std::cerr<<"open ratio "<<(double)u/(double)l<<" at";for(auto d:lo)std::cerr<<" "<<d;std::cerr<<std::endl;return false;}
 int m=(lo[j]+hi[j])/2;Five left=hi,right=lo;left[j]=right[j]=m;
 return cover(lo,left)&&cover(right,hi);
}
int main(int argc,char**argv){
 for(int i=0;i<6;i++){std::cin>>axlo[i]>>axhi[i]>>bzlo[i]>>bzhi[i];assert(axlo[i]<=axhi[i]&&axhi[i]<Q&&axlo[i]>-Q&&bzlo[i]>=-Q&&bzlo[i]<=bzhi[i]&&bzhi[i]<=Q);}
 assert(std::cin&&8*axlo[0]>Q&&bzlo[0]>0);
 for(int j=1;j<6;j++){
  if(argc>2&&j!=atoi(argv[2]))continue;
  Five l{},h{};for(int i=1;i<6;i++){l[i]=-Q;h[i]=Q;}l[j]=h[j]=Q;
  if(!cover(l,h))return 1;
  std::cout<<"anchor "<<j<<" nodes "<<nodes<<" leaves "<<leaves<<std::endl;
 }
}
