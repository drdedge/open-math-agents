// Directed integer bounds for the two-strip comparison of cross-sectional areas.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
using I=std::int64_t;
using Box=std::array<int,6>;
constexpr I Q=1000000, INF=2000000000000LL;
I loCos[721],hiCos[721],nodes=0,empty=0,finished=0;
I ceil_div(I a,I b){assert(a>=0 && b>0);return a/b+(a%b!=0);}
I mul_up(I a,I b){return ceil_div(a*b,Q);}
I fl(I a,I b){assert(b>0);return a/b-(a%b<0);}
struct Strip {I sinlo,sinhi,coslo,invlo,invhi,hhi;};
bool moment(const Strip p[5],I dl,I dh,I eu,int N,int M){
    std::array<I,32>w{},radius{},factor{};
    for(I j=0;j<M;j++){
        I v2=2*j+1,v3=3*j*j+3*j+1,v4=4*j*j*j+6*j*j+4*j+1;
        I W=3*Q*M*v2+2*dh*v3, B=2*M*W, A=4*Q*M*v3+3*dh*v4;
        w[j]=ceil_div(W,6*M*M*M);
        I tl=Q*A/B, th=ceil_div(Q*A,B);
        I r=INF;
        for(int k=0;k<4;k++)if(p[k].sinlo){
            I v=p[k].invhi-fl(p[k].coslo*(p[k].coslo>=0?tl:th),Q);
            assert(v>=0);
            r=std::min(r,ceil_div(v*Q,p[k].sinlo));
        }
        radius[j]=r;factor[j]=Q+mul_up(eu,th);
    }
    I goal=mul_up(dh,dh),total=0;
    for(I i=0;i<N;i++){
        I gden=std::max<I>(0,Q-ceil_div(std::min(eu,dl)*(i+1)*Q,dl*N));
        I rlo=200*Q;
        for(int k=0;k<5;k++){
            const auto &a=p[k];
            I c=a.coslo;
            I axial=fl(c*(c>=0?i:i+1)*Q,N*(c>=0?dh:dl));
            I low=std::max<I>(0,a.invlo+axial)*Q/a.sinhi;
            I gap=k==4?Q*(N-i-1)/N:gden;
            if(a.hhi)low=std::max(low,gap*Q/a.hhi);
            rlo=std::min(rlo,low);
        }
        I area=0;
        for(I j=0;j<M;j++){
            I g=gden?ceil_div(factor[j]*Q,gden):INF;
            I v=(rlo&&radius[j]<INF)?ceil_div(radius[j]*Q,rlo):INF;
            // The perspective of the chord-fraction bound increases in both variables.
            I upper;
            if(v>=INF && g>=INF){area=INF;break;}
            if(v>=g)upper=g;
            else if(g>=INF)upper=2*v;
            else upper=2*v-static_cast<I>((__int128(v)*v)/g);
            area+=mul_up(w[j],upper);
        }
        assert(area>0);
        I negw=(3*N*(2*i+1)-2*(3*i*i+3*i+1))*Q/(6*N*N*N);
        total+=negw*Q/area;
        if(total>goal)return true;
    }
    return false;
}
bool visit(Box l,Box h,I dl,I dh){
    ++nodes;
    for(int i=0;i<6;i++){
        l[i]=std::max(l[i],720-std::accumulate(h.begin(),h.end(),0)+h[i]);
        h[i]=std::min(h[i],720-std::accumulate(l.begin(),l.end(),0)+l[i]);
        if(l[i]>h[i]){++empty;return true;}
    }
    I product=Q; I suffix[6];for(int i=5;i>=0;i--){suffix[i]=product;product=mul_up(product,hiCos[l[i]]);}
    dh=std::min(dh,product); if(dh<dl){++empty;return true;}
    Strip p[5];int lsum=0,hsum=0;
    const int ltot=std::accumulate(l.begin(),l.end(),0),htot=std::accumulate(h.begin(),h.end(),0);
    I pref=Q,eu=0;int j=0;
    for(int i=0;i<5;i++){
        lsum+=l[i];hsum+=h[i];
        int a=std::max(lsum,720-htot+hsum),b=std::min(hsum,720-ltot+lsum);
        I shi=hiCos[std::max({0,360-b,a-360})],slo=std::min(loCos[std::abs(a-360)],loCos[std::abs(b-360)]);
        pref=mul_up(pref,hiCos[l[i]]);
        p[i]={slo,shi,loCos[b],Q*Q/pref,ceil_div(suffix[i]*Q,dl),mul_up(pref,shi)};
        if(i<4){eu=std::max(eu,mul_up(std::max<I>(0,-loCos[b]),pref));}
    }
    eu=std::min(eu,dh);
    for(int i=1;i<6;i++)if(h[i]-l[i]>h[j]-l[j])j=i;
    const int width=h[j]-l[j];
    if(moment(p,dl,dh,eu,10,2) || (width<=36 && moment(p,dl,dh,eu,24,5)) ||
       (width<=10 && moment(p,dl,dh,eu,48,9))){++finished;return true;}
    if(dh-dl>800*std::max(1,width)){
        I m=(dh+dl)/2;
        return visit(l,h,dl,m)&&visit(l,h,m,dh);
    }
    if(width<=1){
        if(dh-dl>20){
            I m=(dh+dl)/2;return visit(l,h,dl,m)&&visit(l,h,m,dh);
        }
        std::cout<<"unresolved";for(int i=0;i<6;i++)std::cout<<" "<<l[i]<<","<<h[i];
        std::cout<<" d "<<dl<<","<<dh<<std::endl;return false;
    }
    int m=(l[j]+h[j])/2;Box a=h,b=l;a[j]=b[j]=m;
    return visit(l,a,dl,dh)&&visit(b,h,dl,dh);
}
int main(int argc,char** argv){
    assert(argc==5);for(int i=0;i<=720;i++)std::cin>>loCos[i]>>hiCos[i];assert(std::cin);
    Box l{},h;h.fill(260);l[0]=std::atoi(argv[1]);h[0]=std::atoi(argv[2]);
    bool ok=visit(l,h,std::atoll(argv[3]),std::atoll(argv[4]));
    std::cout<<nodes<<" nodes "<<finished<<" moment leaves "<<empty<<" empty leaves"<<std::endl;
    return !ok;
}
