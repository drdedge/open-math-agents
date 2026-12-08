#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <string>
#include <iostream>
#include <stdexcept>

using Q = mpq_class;
constexpr int N=6, P=21, bins=192, scale=1000000, slope_scale=64;
using Slopes = std::array<int,N>;
struct Pair { int i,j; };
std::array<Pair,P> pairs;
std::array<std::array<Slopes,bins>,2> radius;
int dmax;
long nodes=0, leaves=0, open=0;
struct Line {int m,c; Q start;};

// y is measured in slope_scale/scale units and chord length in 1/scale.
long area_bound(const std::array<int,P>& order,const std::array<int,P>& gap,
                const Slopes& radii,bool lower){
    std::array<Line,P> hull;
    int size=0;
    for(int idx:order){
        auto [i,j]=pairs[idx];
        int m=gap[idx], c=radii[i]+radii[j];
        if(size && hull[size-1].m==m){
            if(hull[size-1].c<=c) continue;
            --size;
        }
        Q start;
        while(size){
            const auto& old=hull[size-1];
            start=Q(c-old.c,m-old.m);
            start.canonicalize();
            if(start>old.start) break;
            --size;
        }
        hull[size]={m,c,size ? start : Q(0)}; ++size;
    }
    Q area=0;
    for(int k=0;k<size;k++){
        const auto& line=hull[k];
        Q right;
        if(k+1<size) right=hull[k+1].start;
        else if(line.m>0) right=Q(line.c,line.m);
        else throw std::runtime_error("unbounded transverse coordinate");
        if(line.m>0){
            Q end(line.c,line.m);
            end.canonicalize();
            if(right>end) right=end;
        }
        right.canonicalize();
        if(right>line.start)
            area+=(right-line.start)*(2*line.c-line.m*(right+line.start))/2;
    }
    area/=scale; // Rounding once per height slab keeps the moment integral small.
    mpz_class rounded;
    if(lower) mpz_fdiv_q(rounded.get_mpz_t(),area.get_num_mpz_t(),area.get_den_mpz_t());
    else mpz_cdiv_q(rounded.get_mpz_t(),area.get_num_mpz_t(),area.get_den_mpz_t());
    if(!rounded.fits_slong_p()) throw std::overflow_error("area");
    return rounded.get_si();
}
bool excludes(const Slopes& lo,const Slopes& hi){
    std::array<mpz_class,2> moment;
    for(int side=0;side<2;side++){
        std::array<int,P> gaps,order;
        for(int k=0;k<P;k++){
            auto [i,j]=pairs[k]; order[k]=k;
            gaps[k]=i==j ? 0 : side ? std::max(hi[i]-lo[j],hi[j]-lo[i])
                                    : std::max({0,lo[i]-hi[j],lo[j]-hi[i]});
        }
        std::sort(order.begin(),order.end(),[&](int i,int j){return gaps[i]<gaps[j];});
        for(int k=0;k<bins;k++){
            long a=area_bound(order,gaps,radius[side][k],side==1);
            moment[side]+=mpz_class(a)*(2*k+1);
        }
    }
    return moment[1]*scale*scale>moment[0]*dmax*dmax;
}
void visit(Slopes lo,Slopes hi){
    if(open) return; // One unresolved leaf suffices to return an inconclusive result.
    ++nodes;
    if(excludes(lo,hi)){++leaves;return;}
    int j=0;
    for(int k=1;k<N;k++) if(hi[k]-lo[k]>hi[j]-lo[j]) j=k;
    if(hi[j]-lo[j]<=1){++open;return;}
    int mid=(lo[j]+hi[j])/2;
    auto left=hi; left[j]=mid;
    visit(lo,left);
    lo[j]=mid;
    visit(lo,hi);
}
int main(int argc,char** argv){
    bool radii_mode=argc>=2 && std::string(argv[1])=="--radii";
    int dmin=0,delta=0;
    bool box_mode=argc>=2 && std::string(argv[1])=="--box";
    int count=0;
    for(int i=0;i<N;i++)for(int j=i;j<N;j++) pairs[count++]={i,j};
    if(radii_mode){
        if(argc!=3) return 2;
        dmax=std::stoi(argv[2]);
        if(dmax<=0 || dmax>scale) return 2;
        for(int k=0;k<bins;k++) for(int side=0;side<2;side++) for(int i=0;i<N;i++){
            int& r=radius[side][k][i];
            if(!(std::cin>>r) || r<0 || r>200000000) return 2;
        }
    }else{
        if((box_mode && argc!=2 && argc!=4) || (!box_mode && argc>2)) return 2;
        delta=box_mode ? 0 : argc==2 ? std::stoi(argv[1]) : 100;
        if(delta<0 || delta>10000) return 2;
        Slopes hlo,hhi,blo,bhi;
        for(int i=0;i<N;i++){
            if(box_mode){
                if(!(std::cin>>hlo[i]>>hhi[i]>>blo[i]>>bhi[i])) return 2;
            }else{
                int h,b;
                if(!(std::cin>>h>>b) || h<10000 || h>4000000 || b< -scale || b>scale) return 2;
                hlo[i]=h-delta; hhi[i]=h+delta; blo[i]=b-delta; bhi[i]=b+delta;
            }
            if(hlo[i]<10000 || hlo[i]>hhi[i] || hhi[i]>4000000 ||
               blo[i]< -scale || blo[i]>bhi[i] || bhi[i]>scale) return 2;
        }
        dmin=-*std::min_element(bhi.begin(),bhi.end());
        dmax=-*std::min_element(blo.begin(),blo.end());
        if(box_mode && argc==4){
            int lower=std::stoi(argv[2]),upper=std::stoi(argv[3]);
            if(lower<=0 || lower>upper || upper>scale) return 2;
            dmin=std::max(dmin,lower); dmax=std::min(dmax,upper);
        }
        if(dmin<=0 || dmin>dmax) return 2;
        for(int k=0;k<bins;k++) for(int i=0;i<N;i++){
            int lowb=std::max(blo[i],-dmax);
            int j=lowb<0 ? k+1 : k;
            int den=lowb<0 ? dmin : dmax;
            Q neg=Q(scale, hhi[i])*(1+Q(lowb,den)*Q(j,bins));
            Q pos=Q(scale,hlo[i])*(1-Q(lowb,scale)*Q(lowb<0?k+1:k,bins));
            neg*=scale; pos*=scale;
            neg.canonicalize(); pos.canonicalize();
            mpz_class l,u;
            mpz_fdiv_q(l.get_mpz_t(),neg.get_num_mpz_t(),neg.get_den_mpz_t());
            mpz_cdiv_q(u.get_mpz_t(),pos.get_num_mpz_t(),pos.get_den_mpz_t());
            if(l>200000000) l=200000000; // A smaller negative-side radius is conservative.
            radius[1][k][i]=l<0 ? 0 : l.get_si();
            radius[0][k][i]=u.get_si();
        }
    }
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){
        Slopes lo{},hi; hi.fill(slope_scale);
        hi[i]=0; lo[j]=slope_scale;
        visit(lo,hi);
    }
    if(radii_mode) std::cout<<"radii dmax "<<dmax;
    else if(box_mode) std::cout<<"d "<<dmin<<".."<<dmax;
    else std::cout<<"delta "<<delta;
    std::cout<<" nodes "<<nodes<<" certified "<<leaves<<" open "<<open<<'\n';
    return open?1:0;
}
