I pc[721][7];
struct Slope{int n,d;};
bool slope_lt(Slope x,Slope y){return x.n*y.d<y.n*x.d;}
I tight(const int*low,const int*high,int start,int stop){
 int l[7],h[7],dir=start<stop?1:-1,n=abs(stop-start);
 for(int j=0;j<=n;j++){l[j]=low[start+j*dir];h[j]=high[start+j*dir];}
 assert(l[0]==h[0]);
 int pos=0,yp=l[0];I product=Q;Slope previous{0,1};
 while(pos<n){
   Slope a{-10000,1},b{10000,1},chosen{0,1};int ia=0,ib=0,next=-1;
   for(int j=pos+1;j<=n;j++){
     Slope lower{l[j]-yp,j-pos},upper{h[j]-yp,j-pos};
     if(slope_lt(b,lower)){chosen=b;next=ib;break;}
     if(slope_lt(upper,a)){chosen=a;next=ia;break;}
     if(slope_lt(a,lower)){a=lower;ia=j;}
     if(slope_lt(upper,b)){b=upper;ib=j;}
   }
   if(next<0){
     if(a.n>0){chosen=a;next=ia;}
     else if(b.n<0){chosen=b;next=ib;}
     else{chosen={0,1};next=n;}
   }
   assert(next>pos&&next<=n);
   if(pos){
      if(slope_lt(previous,chosen))assert(yp==h[pos]);
      if(slope_lt(chosen,previous))assert(yp==l[pos]);
   }
   int dy=chosen.n*(next-pos);assert(dy%chosen.d==0);
   for(int j=pos+1;j<=next;j++){int y=yp*chosen.d+chosen.n*(j-pos);assert(l[j]*chosen.d<=y&&y<=h[j]*chosen.d);}
   yp+=dy/chosen.d;int dx=abs(dy/chosen.d),num=next-pos;
   if(dx>=360*num){for(int j=0;j<=n;j++)for(int z=j+1;z<=n;z++)if(max(l[j]-h[z],l[z]-h[j])>=360*(z-j))return 0;return Q;}
   product=mh(product,pc[dx][num]);previous=chosen;pos=next;
 }
 if(previous.n>0)assert(yp==l[n]);
 if(previous.n<0)assert(yp==h[n]);
 return product;
}
