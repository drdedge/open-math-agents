#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <cmath>
#include <limits>
using namespace std;
using I=long long;constexpr I Q=1000000;constexpr int F=720;
#ifdef FINE_SLICES
constexpr int N=64,T=8;
#else
constexpr int N=32,T=4;
#endif
I lo[F+1],hi[F+1];int maxlevel=25;
I ceilq(I a,I b){assert(b>0);return a>=0?(a+b-1)/b:a/b;}
I floorq(I a,I b){return -ceilq(-a,b);}
I mh(I a,I b){return ceilq(a*b,Q);}
I ml(I a,I b){return floorq(a*b,Q);}
I dh(I a,I b){return ceilq(a*Q,b);}
I dl(I a,I b){return floorq(a*Q,b);}
struct Box{array<int,6> l{},h{720,720,720,720,720,720};I d=333333,D=421875;};
struct Ring{int a,b;I U,V,c,sh,sl,hor;};
I cp[8][721];
I tm[T],tl[T],tu[T],sm[N],wl[N],wr[N];
#include "../unequal-fork/tangent.inc"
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
#ifdef EXPANDED_BOTTOM
// With u the early positive moment fraction, every negative slab contributes
// at least max(early[i]*u, late[i]*(1-u)). The minimum of their sum is at a kink.
I allocation_bound(const array<I,N>& early,const array<I,N>& late){
    I best=numeric_limits<I>::max();
    for(int j=0;j<N;j++){
        I denominator=early[j]+late[j];
        if(!denominator)continue;
        I total=0;
        for(int i=0;i<N;i++)total+=max(early[i]*late[j],late[i]*early[j]);
        best=min(best,floorq(total,denominator));
    }
    return best==numeric_limits<I>::max()?0:best;
}
#endif
I test(Box &B,int mesh){
 int preL[8]={},preH[8]={};for(int j=1;j<=5;j++){preL[j]=B.l[j];preH[j]=B.h[j];}preH[6]=720;preL[7]=preH[7]=720;
 I global=tangent(preL,preH,0,7);if(global<B.d)return 9*Q;B.D=min(B.D,global);
 I R[N+1],W[T];fill(R,R+N+1,1000*Q);fill(W,W+T,10000000000LL);
 quad(B.D);I E=0;
#ifdef EXPANDED_BOTTOM
 I bottom_horizontal=0;
#endif
 for(int i=1;i<=6;i++){
    I wi[T]={};bool any=false;int first=720,last=0;I dm=0;
    for(int a=(i<=5?B.l[i]:0);a<(i<=5?B.h[i]:720);a+=mesh){
        int b=min(a+mesh,i<=5?B.h[i]:720);
        // Upper products by dynamic programming over all intermediate angle anchors.
        int L[8]={},H[8]={};
        for(int z=1;z<=5;z++){L[z]=B.l[z];H[z]=B.h[z];}
        H[6]=720;L[7]=H[7]=720;L[i]=a;H[i]=b;
        I f[8]={Q},rev[8]={};rev[7]=Q;
        for(int j=1;j<=i;j++){
          f[j]=Q;for(int k=0;k<j;k++){int h=max({0,L[j]-H[k],L[k]-H[j]});
           f[j]=min(f[j],mh(f[k],cp[j-k][h]));}
        }
        for(int j=6;j>=i;j--){
          rev[j]=Q;for(int k=j+1;k<=7;k++){int h=max({0,L[j]-H[k],L[k]-H[j]});rev[j]=min(rev[j],mh(rev[k],cp[k-j][h]));}
        }
        I U=f[i],V=rev[i];if(mh(U,V)<B.d)continue;
        if(tangent(L,H,0,7)<B.d)continue;
        U=min(U,tangent(L,H,0,i));V=min(V,tangent(L,H,i,7));if(mh(U,V)<B.d)continue;
        any=true;first=min(first,a);last=max(last,b);dm=max(dm,mh(U,V));
        I c=lo[b],sh=hi[max({0,360-b,a-360})],sl=min(lo[abs(360-a)],lo[abs(360-b)]),hor=mh(U,sh);
        if(i<6)E=max(E,mh(U,max(0LL,-c)));
        I ir=dl(Q,U),ei=min(Q,dh(mh(U,max(0LL,-c)),B.d));
#ifdef EXPANDED_BOTTOM
        if(i==6){bottom_horizontal=max(bottom_horizontal,hor);continue;}
#endif
        for(int j=0;j<=N;j++){I s=j*(Q/N);I step=floorq(c*s,c<0?B.d:B.D);
          R[j]=min(R[j],max(dl(max(0LL,ir+step),sh),dl(Q-mh(ei,s),hor)));}
        if(i<6)for(int k=0;k<T;k++){
           I v=sl<=0?10000000000LL:dh(dh(V,B.d)-ml(c,c<0?tu[k]:tl[k]),sl);
           wi[k]=max(wi[k],v);}
    }
    if(!any)return 9*Q;
    if(i<6){B.l[i]=first;B.h[i]=last;}
    B.D=min(B.D,dm);
    if(i<6)for(int k=0;k<T;k++)W[k]=min(W[k],wi[k]);
 }
 E=min(E,421875LL);I ratio=min(Q,dh(E,B.d));
#ifdef EXPANDED_BOTTOM
 assert(bottom_horizontal>0);
 for(int j=0;j<=N;j++){
    I s=j*(Q/N);
    R[j]=min(R[j],dl(Q-mh(ratio,s),bottom_horizontal));
 }
 array<I,N> early{},late{};
#endif
 I ans=0;
 for(int j=0;j<N-1;j++){
    I left=j*(Q/N),right=(j+1)*(Q/N);if(!R[j]||!R[j+1])continue;
    I inv=mh(wl[j],dh(Q,R[j]))+mh(wr[j],dh(Q,R[j+1]));
    I eg=mh(wl[j],dh(Q,Q-mh(ratio,left)))+mh(wr[j],dh(Q,Q-mh(ratio,right)));
    I den=0;
#ifdef EXPANDED_BOTTOM
    I early_mass=0;
#endif
    for(int k=0;k<T;k++){
       I g=mh(Q+mh(E,tu[k]),eg);
       I z=W[k]>1000*Q?g:mh(W[k],inv);I f=g;
       if(z<g){I diff=g-z;f-=floorq(diff*diff,g);}
       den+=mh(tm[k],f);
#ifdef EXPANDED_BOTTOM
       if(k+1==T/2)early_mass=den;
#endif
    }
    ans+=dl(sm[j],den);
#ifdef EXPANDED_BOTTOM
    early[j]=dl(sm[j],early_mass);
    late[j]=dl(sm[j],den-early_mass);
#endif
 }
#ifdef EXPANDED_BOTTOM
 if(ans<=mh(B.D,B.D))ans=max(ans,allocation_bound(early,late));
#endif
 return dl(ans,mh(B.D,B.D));
}
I nodes=0,leaves=0,fail=0,worst=9*Q;
void visit(Box B,int level){
 ++nodes;int mesh=level<12?4:level<21?2:1;
 I c=test(B,mesh);
 if(c>Q){leaves++;worst=min(worst,c);return;}
 if(level>=maxlevel){++fail;if(fail<8){cout<<"fail "<<c<<" "<<B.d<<" "<<B.D;for(int i=1;i<=4;i++)cout<<" "<<B.l[i]<<":"<<B.h[i];cout<<endl;}return;}
 // Initially concentrate on the common parent, then the depth-two constraint.
 double scales[]={0,.08,.32,.17,.55,.65};int split=0;double score=(B.D-B.d)/320.;
 for(int k=1;k<=5;k++){double v=(B.h[k]-B.l[k])*scales[k];if(v>score&&B.h[k]-B.l[k]>1){score=v;split=k;}}
 Box A=B;
 if(split){int m=(B.l[split]+B.h[split])/2;A.h[split]=m;B.l[split]=m;}
 else{I m=(B.d+B.D)/2;A.D=m;B.d=m;}
 visit(A,level+1);visit(B,level+1);
}
int main(int argc,char**argv){
 for(int k=0;k<=720;k++)cin>>lo[k]>>hi[k];assert(cin&&Q%N==0);
 for(int a=0;a<350;a++){tanlo[a]=dl(lo[360-a],hi[a]);tanhi[a]=dh(hi[360-a],lo[a]);}
 for(int len=1;len<=7;len++)for(int dx=0;dx<=720;dx++){I v=Q;int a=dx/len;
 if(a>=360){cp[len][dx]=0;continue;}
 for(int j=0;j<len;j++)v=mh(v,hi[a]);
 cp[len][dx]=v;}
 Box B;if(argc>1)maxlevel=atoi(argv[1]);if(argc>2)B.d=atoi(argv[2]);if(argc>3)B.D=atoi(argv[3]);
 visit(B,0);cout<<B.d<<".."<<B.D<<" nodes "<<nodes<<" leaves "<<leaves<<" unresolved "<<fail<<" worst "<<worst<<endl;assert(fail==0);
}
