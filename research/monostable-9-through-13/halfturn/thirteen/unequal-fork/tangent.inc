I tanlo[721],tanhi[721];
I tangent(const int* L,const int* H,int a,int b){
 int q[8]={}; int n=b-a;
 for(int j=a;j<=b;j++)q[j]=max(L[j],min(H[j],(L[a]+(H[b]-L[a])*(j-a)/n)));
 for(int s=0;s<6;s++){
   for(int j=a;j<=b;j++){int v=j==a?q[j+1]:j==b?q[j-1]:(q[j-1]+q[j+1])/2;q[j]=max(L[j],min(H[j],v));}
 }
 I prod=Q,cl[8]={},ch[8]={};
 for(int j=a;j<b;j++){
    int d=q[j+1]-q[j],k=abs(d);if(k>=350)return Q;
    prod=mh(prod,hi[k]);I lb=d>=0?tanlo[k]:-tanhi[k],ub=d>=0?tanhi[k]:-tanlo[k];
    cl[j]+=lb;ch[j]+=ub;cl[j+1]-=ub;ch[j+1]-=lb;
 }
 I corr=0;for(int j=a;j<=b;j++)corr+=max({0LL,cl[j]*(L[j]-q[j]),ch[j]*(H[j]-q[j])});
 I factor=Q+ceilq(corr*4364,1000000LL*n);
 for(int j=0;j<n;j++){prod=mh(prod,factor);if(prod>=Q)return Q;}
 return prod;
}
