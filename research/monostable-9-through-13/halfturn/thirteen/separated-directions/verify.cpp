#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
using namespace std;
using I=long long;constexpr I Q=1000000;constexpr int F=720;
I lo[F+1],hi[F+1];int maxlevel=24; I required_ratio=1050000;
I ceilq(I a,I b){assert(b>0);return a>=0?(a+b-1)/b:a/b;}
I floorq(I a,I b){return -ceilq(-a,b);}
I mh(I a,I b){return ceilq(a*b,Q);}
I ml(I a,I b){return floorq(a*b,Q);}
I dh(I a,I b){return ceilq(a*Q,b);}
I dl(I a,I b){return floorq(a*Q,b);}
struct Box{array<int,7> l{},h{720,720,720,720,720,720,720};I d=349000,D=481000;};
I cp[8][721];
#include "../unequal-fork/tangent.inc"
constexpr int S=64; constexpr int group_count=3; array<int,3> masks{};
// In equiangular dual coordinates the same area scale applies at every height.
I section_area(array<I,3> widths) {
    sort(widths.begin(), widths.end());
    I a=widths[0], b=widths[1], c=widths[2];
    I excess=max(0LL,a+b-c);
    return 4*a*b-excess*excess;
}
constexpr int step=8,N=720/step;
I transition[2][N][N];
int edge_change[7];
void local_products(const Box &B,I pre[7][N],I post[7][N],int cutoff){
  // Adjacent colatitude bins contain every path, including bin boundaries.
  if(!transition[0][0][0]){
     for(int a=0;a<N;a++)for(int b=0;b<N;b++){
         int x=step*a, y=step*b;
         I sin1=min(lo[abs(360-x)],lo[abs(360-(x+step))]);
         I sin2=min(lo[abs(360-y)],lo[abs(360-(y+step))]);
         int gap=max(0,abs(x-y)-step);
         transition[0][a][b]=max(0LL,hi[gap]);
         transition[1][a][b]=max(0LL,hi[gap]-ml(Q-cutoff,ml(sin1,sin2)));
     }
  }
  int left[7],right[7];
  for(int i=1;i<=6;i++){left[i]=B.l[i]/step;right[i]=(B.h[i]-1)/step;}
  for(int b=left[1];b<=right[1];b++)pre[1][b]=max(0LL,hi[b*step]);
  for(int b=left[6];b<=right[6];b++)post[6][b]=max(0LL,hi[720-(b+1)*step]);
  for(int i=2;i<=6;i++)for(int b=left[i];b<=right[i];b++)
     for(int a=left[i-1];a<=right[i-1];a++)
        pre[i][b]=max(pre[i][b],mh(pre[i-1][a],transition[edge_change[i-1]][a][b]));
  for(int i=5;i>=1;i--)for(int b=left[i];b<=right[i];b++)
     for(int a=left[i+1];a<=right[i+1];a++)
        post[i][b]=max(post[i][b],mh(post[i+1][a],transition[edge_change[i]][a][b]));
}

I cutoff, sine_floor;
I test(Box &B,int mesh){
 I pre[7][N]={},post[7][N]={};local_products(B,pre,post,cutoff);
 int preL[8]={},preH[8]={};for(int j=1;j<=5;j++){preL[j]=B.l[j];preH[j]=B.h[j];}preL[6]=B.l[6];preH[6]=B.h[6];preL[7]=preH[7]=720;
 I global=tangent(preL,preH,0,7);if(global<B.d)return 9*Q;B.D=min(B.D,global);
 I rp[7][S]={},rn[7][S];for(int i=1;i<=6;i++)fill(rn[i],rn[i]+S,20000*Q);
 I bmin[7]={},neg_upper[7][S]={};
 for(int i=1;i<=6;i++){bmin[i]=Q;}
 for(int i=1;i<=6;i++){
    bool any=false;int first=720,last=0;I dm=0;
    for(int a=B.l[i];a<B.h[i];a+=mesh){
        int b=min(a+mesh,B.h[i]);
        // Upper products by dynamic programming over all intermediate angle anchors.
        int L[8]={},H[8]={};
        for(int z=1;z<=5;z++){L[z]=B.l[z];H[z]=B.h[z];}
        L[6]=B.l[6];H[6]=B.h[6];L[7]=H[7]=720;L[i]=a;H[i]=b;
        I f[8]={Q},rev[8]={};rev[7]=Q;
        for(int j=1;j<=i;j++){
          f[j]=Q;for(int k=0;k<j;k++){int h=max({0,L[j]-H[k],L[k]-H[j]});
           f[j]=min(f[j],mh(f[k],cp[j-k][h]));}
        }
        for(int j=6;j>=i;j--){
          rev[j]=Q;for(int k=j+1;k<=7;k++){int h=max({0,L[j]-H[k],L[k]-H[j]});rev[j]=min(rev[j],mh(rev[k],cp[k-j][h]));}
        }
        int n0=a/step,n1=(b-1)/step+1; I U=min(f[i],*max_element(pre[i]+n0,pre[i]+n1)),V=min(rev[i],*max_element(post[i]+n0,post[i]+n1));if(mh(U,V)<B.d)continue;
        if(tangent(L,H,0,7)<B.d)continue;
        U=min(U,tangent(L,H,0,i));V=min(V,tangent(L,H,i,7));if(mh(U,V)<B.d)continue;
        any=true;first=min(first,a);last=max(last,b);dm=max(dm,mh(U,V));
        I c=lo[b],sh=hi[max({0,360-b,a-360})],sl=min(lo[abs(360-a)],lo[abs(360-b)]),hor=mh(U,sh);

        I bL=c>=0?ml(dl(B.d,V),c):ml(U,c);
        bL=max(bL,-B.D);if(i==6)bL=-B.D;
        bmin[i]=min(bmin[i],bL);
        for(int k=0;k<S;k++){I l=Q*k/S,h=Q*(k+1)/S;
           I neg=ml(bL,bL<0?h:l);I v=dl(max(0LL,Q+dl(neg,neg<0?B.d:B.D)),hor);
           I cv=ml(c,c<0?h:l);v=max(v,dl(max(0LL,dl(Q,U)+dl(cv,cv<0?B.d:B.D)),sh));v=max(v,dl(Q-h,hor));rn[i][k]=min(rn[i][k],v);
           I nu=sl>0?dh(dh(V,B.d)+dh(mh(hi[a],hi[a]>0?h:l),hi[a]>0?B.d:B.D),sl):20000*Q;neg_upper[i][k]=max(neg_upper[i][k],nu);
           I pos=ml(bL,bL<0?h:l);I g=ml(dl(B.d,V),sl);
           I up=g>0?dh(Q-pos,g):20000*Q;if(sl>0)up=min(up,dh(dh(V,B.d)-ml(c,c<0?h:l),sl));rp[i][k]=max(rp[i][k],up);}
    }
    if(!any)return 9*Q;
    B.l[i]=first;B.h[i]=last;B.D=min(B.D,dm);
 }

 // Compare every negative-side slab with every positive-side slab.
 I Gupper[6][S];
 for(int g=0;g<group_count;g++)for(int t=0;t<S;t++){
    int M=masks[g];I w=20000*Q;
    for(int i=1;i<=6;i++)if((M>>(i-1))&1)w=min(w,rp[i][t]);
    Gupper[g][t]=w;
 }
 I lower_area[S], upper_area[S], factor[S][3]={};
 for(int k=0;k<S;k++){
    array<I,3> positive{}, negative{};
    for(int g=0;g<3;g++){
       positive[g]=Gupper[g][k];
       negative[g]=200*Q;
       for(int i=1;i<=6;i++)if((masks[g]>>(i-1))&1)
           negative[g]=min(negative[g],rn[i][k]);
    }
    for(int g=0;g<3;g++){
       // The selected strip is compared with the narrower of the other two.
       I u=20000*Q;
       for(int i=1;i<=6;i++)if((masks[g]>>(i-1))&1)u=min(u,neg_upper[i][k]);
       I v=min(negative[(g+1)%3],negative[(g+2)%3]);
       if(u<200*Q && ml(4*sine_floor,v)>0)factor[k][g]=max(0LL,Q-dh(u,ml(4*sine_floor,v)));
    }
    sort(positive.begin(),positive.end());
    // A missing third bound gives the enclosing two-strip parallelogram.
    if(positive[1]>=200*Q)upper_area[k]=0;
    else if(positive[2]>=200*Q)upper_area[k]=4*positive[0]*positive[1];
    else upper_area[k]=section_area(positive);
    lower_area[k]=section_area(negative);
 }
 I ans=0;
 for(int s=0;s<S;s++){
     __int128 den=0;bool skip=false;
     for(int t=0;t<S;t++){
          I ratios[3]; I smallest=1001*Q, second_smallest=1001*Q;
          for(int g=0;g<group_count;g++){
               int M=masks[g];I lb=1000*Q;
               for(int i=1;i<=6;i++)if((M>>(i-1))&1){
                    I b=bmin[i];I sl=b>=0?Q*s/S:Q*(s+1)/S,tl=b>=0?Q*t/S:Q*(t+1)/S;
                    I z=ml(b,sl),v=max(0LL,Q+dl(z,z<0?B.d:B.D));I w=Q-ml(b,tl);
                    // Same-strip comparison cancels its horizontal coefficient.
                    I r=dl(v,w);
                    // The direct width bound uses the narrowest positive-side strip.
                    if(Gupper[g][t]<200*Q)r=max(r,dl(min(200*Q,rn[i][s]),Gupper[g][t]));
                    lb=min(lb,r);
               }
               ratios[g]=lb; if(lb<smallest){second_smallest=smallest;smallest=lb;}
               else second_smallest=min(second_smallest,lb);
          }
          I num=ml(smallest,second_smallest);
          for(int g=0;g<3;g++)num=max(num,ml(factor[s][g],ml(ratios[g],min(ratios[(g+1)%3],ratios[(g+2)%3]))));
          if(upper_area[t]>0)
              num=max(num,(I)min((__int128)1000*Q,((__int128)lower_area[s]*Q/upper_area[t])*sine_floor*sine_floor/(Q*Q)));
          if(num<=0){skip=true;break;}
          den+=((__int128)(2*t+1)*Q*Q+num-1)/num;
     }
     if(!skip)ans+=(I)((__int128)(2*s+1)*Q*Q/den);
 }
 return dl(ans,mh(B.D,B.D));
}
I nodes=0,leaves=0,fail=0,worst=9*Q;
void visit(Box B,int level){
 if(fail)return;
 ++nodes;int mesh=level<12?4:level<21?2:1;
 I c=test(B,mesh);
 if(c>required_ratio){leaves++;worst=min(worst,c);return;}
 if(level>=maxlevel){++fail;if(fail<8){cout<<"fail "<<c<<" "<<B.d<<" "<<B.D;for(int i=1;i<=6;i++)cout<<" "<<B.l[i]<<":"<<B.h[i];cout<<endl;}return;}
 // Relative scales select a split only. Both closed child intervals are visited.
 double scales[]={0,.08,.32,.17,.55,.65,.6};int split=0;double score=(B.D-B.d)/320.;
 for(int k=1;k<=6;k++){double v=(B.h[k]-B.l[k])*scales[k];if(v>score&&B.h[k]-B.l[k]>1){score=v;split=k;}}
 Box A=B;
 if(split){int m=(B.l[split]+B.h[split])/2;A.h[split]=m;B.l[split]=m;}
 else{I m=(B.d+B.D)/2;A.D=m;B.d=m;}
 visit(A,level+1);visit(B,level+1);
}
int main(int argc,char**argv){
 for(int k=0;k<=720;k++){ cin>>lo[k]>>hi[k]; }
 assert(cin && Q%S==0);
 for(int a=0;a<350;a++){tanlo[a]=dl(lo[360-a],hi[a]);tanhi[a]=dh(hi[360-a],lo[a]);}
 for(int len=1;len<=7;len++)for(int dx=0;dx<=720;dx++){I v=Q;int a=dx/len;
 if(a>=360){cp[len][dx]=0;continue;}
 for(int j=0;j<len;j++)v=mh(v,hi[a]);
 cp[len][dx]=v;}
 Box B;
 assert(argc==7);cutoff=atoi(argv[5]);sine_floor=atoi(argv[6]);assert(cutoff>=0 && sine_floor>0 && cutoff*cutoff+sine_floor*sine_floor<=Q*Q);maxlevel=atoi(argv[1]);assert(maxlevel>0 && maxlevel<=48);
 int used=0;
 for(int g=0;g<3;g++){
     masks[g]=atoi(argv[2+g]);
     assert(masks[g]>0 && masks[g]<=63 && !(used&masks[g]));
     used|=masks[g];
 }
 assert(used==63);
 for(int j=1;j<=5;j++){
   int corresponding=3<<(j-1);
   edge_change[j]=1;
   for(int g=0;g<3;g++)if((masks[g]&corresponding)==corresponding)edge_change[j]=0;
 }
 required_ratio=Q;
 visit(B,0);
 cout<<"groups";for(int g=0;g<3;g++)cout<<" "<<masks[g];
 cout<<" "<<B.d<<".."<<B.D<<" nodes "<<nodes<<" leaves "<<leaves
     <<" unresolved "<<fail<<" worst "<<worst<<endl;
 return fail?1:0;
}
