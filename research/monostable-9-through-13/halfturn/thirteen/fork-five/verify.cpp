#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <cmath>
using namespace std;
using I=long long;constexpr I Q=1000000;constexpr int F=720,N=32,T=4;
I lo[F+1],hi[F+1];int maxlevel=25;
I ceilq(I a,I b){assert(b>0);return a>=0?(a+b-1)/b:a/b;}
I floorq(I a,I b){return -ceilq(-a,b);}
I mh(I a,I b){return ceilq(a*b,Q);}
I ml(I a,I b){return floorq(a*b,Q);}
I dh(I a,I b){return ceilq(a*Q,b);}
I dl(I a,I b){return floorq(a*Q,b);}
struct Box{array<int,5> l{},h{720,720,720,720,720};I d=333333,D=421875;};
I tm[T],tl[T],tu[T],sm[N],wl[N],wr[N];
#include "tangent.inc"
void quad(I D){
 for(int k=0;k<T;k++){I a=k,b=k+1,n=T,i=b*b-a*a,j=b*b*b-a*a*a,m=b*b*b*b-a*a*a*a;
   I v=3*n*i*Q+2*D*j;tm[k]=ceilq(v,6*n*n*n);
   I w=4*n*j*Q+3*D*m;tl[k]=floorq(w*Q,2*n*v);tu[k]=ceilq(w*Q,2*n*v);}
 for(int j=0;j<N;j++){
    I a=j,b=j+1,n=N,i=b*b-a*a,k=b*b*b-a*a*a,m=b*b*b*b-a*a*a*a;
    I v=3*n*i-2*k;sm[j]=floorq(Q*v,6*n*n*n);
    // Weighted s centroid relative to left endpoint, expressed as fraction of slab width.
    I w=4*n*k-3*m-2*a*v; wr[j]=ceilq(w*Q,2*v);wl[j]=ceilq((2*v-w)*Q,2*v);
 }
}
I test(Box &B,int mesh){
 int preL[7]={},preH[7]={};for(int j=1;j<=4;j++){preL[j]=B.l[j];preH[j]=B.h[j];}preH[5]=720;preL[6]=preH[6]=720;
 I global=tight(preL,preH,0,6);if(global<B.d)return 9*Q;B.D=min(B.D,global);
 I R[N+1],W[T];fill(R,R+N+1,1000*Q);fill(W,W+T,10000000000LL);
 quad(B.D);I ebase=0,parentU=0;int pmin=720,pmax=0;
 for(int i=1;i<=4;i++){
    I wi[T]={};bool any=false;int first=720,last=0;I dm=0;
    for(int a=B.l[i];a<B.h[i];a+=mesh){
        int b=min(a+mesh,B.h[i]);
        // Upper products on the full path and its prefix and suffix.
        int L[7]={},H[7]={};
        for(int z=1;z<=4;z++){L[z]=B.l[z];H[z]=B.h[z];}
        H[5]=720;L[6]=H[6]=720;L[i]=a;H[i]=b;
        if(tight(L,H,0,6)<B.d)continue;
        I U=tight(L,H,0,i),V=tight(L,H,6,i);if(mh(U,V)<B.d)continue;
        any=true;first=min(first,a);last=max(last,b);dm=max(dm,mh(U,V));
        I c=lo[b],sh=hi[max({0,360-b,a-360})],sl=min(lo[abs(360-a)],lo[abs(360-b)]),hor=mh(U,sh);
        if(i==4){parentU=max(parentU,U);pmin=min(pmin,a);pmax=max(pmax,b);}
        ebase=max(ebase,mh(U,max(0LL,-c)));
        I ir=dl(Q,U),ei=min(Q,dh(mh(U,max(0LL,-c)),B.d));
        for(int j=0;j<=N;j++){I s=j*(Q/N);I step=floorq(c*s,c<0?B.d:B.D);
          R[j]=min(R[j],max(dl(max(0LL,ir+step),sh),dl(Q-mh(ei,s),hor)));}
        for(int k=0;k<T;k++){
           I v=sl<=0?10000000000LL:dh(dh(V,B.d)-ml(c,c<0?tu[k]:tl[k]),sl);
           wi[k]=max(wi[k],v);}
    }
    if(!any)return 9*Q;
    B.l[i]=first;B.h[i]=last;
    B.D=min(B.D,dm);
    for(int k=0;k<T;k++)W[k]=min(W[k],wi[k]);
 }
 const I cap=Q;
 struct Terminal {I ir,ei,hor,sh,c,cos_hi,emax;};
 vector<Terminal> terminals;
 for(int a=0;a<720;a+=mesh){
    int b=min(a+mesh,720),angle=max({0,a-pmax,pmin-b});
    if(angle>=360)continue;
    I U=mh(parentU,hi[angle]),sh=hi[max({0,360-b,a-360})],hor=mh(U,sh),c=lo[b];
    if(U<=0||hor<=0)continue;
    I emax=mh(U,max(0LL,-c));
    terminals.push_back({dl(Q,U),min(cap,dh(emax,B.d)),hor,sh,c,hi[a],emax});
 }
 auto conditional=[&](I fmin,I fmax){
    I r[N+1];copy(R,R+N+1,r);
    I low=ml(fmin,B.d);
    for(auto v:terminals){
       if(v.emax<low)continue;
       bool primary=v.emax>=B.d;
       I upper=primary?cap:fmax,ei=min(v.ei,upper);
       // From a negative component bound, horizontal magnitude also does not exceed upper*d*sin(theta)/(-cos(theta)).
       I hor=v.hor;
       if(v.cos_hi<0)hor=min(hor,dh(mh(mh(upper,B.D),v.sh),-v.cos_hi));
       for(int j=0;j<=N;j++){
         I x=j*(Q/N),step=floorq(v.c*x,v.c<0?B.d:B.D);
         r[j]=min(r[j],max(dl(max(0LL,v.ir+step),v.sh),dl(Q-mh(ei,x),hor)));
       }
    }
    I e=min(B.D,max(ebase,mh(fmax,B.D))),ed=min(Q,max(fmax,dh(ebase,B.d))),ans=0;
    for(int j=0;j<N;j++){
     I l=j*(Q/N),h=(j+1)*(Q/N);if(!r[j]||!r[j+1]||Q==mh(ed,h))continue;
     I inv=mh(wl[j],dh(Q,r[j]))+mh(wr[j],dh(Q,r[j+1]));
     I eg=mh(wl[j],dh(Q,Q-mh(ed,l)))+mh(wr[j],dh(Q,Q-mh(ed,h)));
     I den=0;
     for(int k=0;k<T;k++){
       I g=mh(Q+mh(e,tu[k]),eg),z=W[k]>1000*Q?g:mh(W[k],inv),f=g;
       if(z<g){I diff=g-z;f-=(I)((__int128)diff*diff/g);}
       den+=mh(tm[k],f);
     }
     ans+=dl(sm[j],den);
    }
    return dl(ans,mh(B.D,B.D));
 };
 I all=conditional(0,Q);
 if(all>Q)return all;
 I best=9*Q;int limits[]={0,850000,970000,1000000};
 for(int k=0;k<3;k++){I c=conditional(limits[k],limits[k+1]);if(c<=Q)return c;best=min(best,c);}
 return best;
}
I nodes=0,leaves=0,fail=0,worst=9*Q;
void visit(Box B,int level){
 ++nodes;int mesh=level<12?4:level<21?2:1;
 I c=test(B,mesh);
 if(c>Q){leaves++;worst=min(worst,c);return;}
 if(level>=maxlevel){++fail;if(fail<8){cout<<"fail "<<c<<" "<<B.d<<" "<<B.D;for(int i=1;i<=4;i++)cout<<" "<<B.l[i]<<":"<<B.h[i];cout<<endl;}return;}
 // Initially concentrate on the common parent, then the depth-two constraint.
 double scales[]={0,.08,.32,.17,.65};int split=0;double score=(B.D-B.d)/320.;
 for(int k=1;k<=4;k++){double v=(B.h[k]-B.l[k])*scales[k];if(v>score&&B.h[k]-B.l[k]>1){score=v;split=k;}}
 Box A=B;
 if(split){int m=(B.l[split]+B.h[split])/2;A.h[split]=m;B.l[split]=m;}
 else{I m=(B.d+B.D)/2;A.D=m;B.d=m;}
 visit(A,level+1);visit(B,level+1);
}
int main(int argc,char**argv){
 for(int k=0;k<=720;k++)cin>>lo[k]>>hi[k];assert(cin&&Q%N==0);
 for(int dx=0;dx<=720;dx++)for(int n=1;n<=6;n++){
   int a=dx/n,rem=dx%n;
   if(a>=360){pc[dx][n]=0;continue;}
   I c=hi[a]-floorq(lo[360-a]*4363*rem,Q*n);
   I z=Q;for(int k=0;k<n;k++)z=mh(z,c);
   pc[dx][n]=z;
 }
 Box B;if(argc>1)maxlevel=atoi(argv[1]);if(argc>2)B.d=atoi(argv[2]);if(argc>3)B.D=atoi(argv[3]);
 visit(B,0);assert(!fail);cout<<B.d<<".."<<B.D<<" nodes "<<nodes<<" leaves "<<leaves<<" unresolved "<<fail<<" worst "<<worst<<endl;
}
