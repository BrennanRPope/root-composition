// (R - R turned over) applied to nv vectors at once. R = a C (1 - a b C)^-1 for "u and v both later". events sorted by u; rv = rank in v (1..n)
#include <stdlib.h>
#include <string.h>
static void side(int n,int nv,const int*rv,float a,float b,const float*x,float*y,int back,int L,int H){ // columns L..H
 int w=H-L;float*F=calloc((size_t)(n+1)*w,4);float*q=malloc(w*4);
 for(int k=0;k<n;k++){int j=back?n-1-k:k;int r=back?n+1-rv[j]:rv[j];memset(q,0,w*4);
  for(int i=r-1;i>0;i-=i&-i){float*f=F+(size_t)i*w;for(int c=0;c<w;c++)q[c]+=f[c];}
  const float*xj=x+(size_t)j*nv+L;float*yj=y+(size_t)j*nv+L;float s=back?-1.f:1.f;
  for(int c=0;c<w;c++){q[c]*=a;yj[c]+=s*q[c];q[c]=xj[c]+b*q[c];}
  for(int i=r;i<=n;i+=i&-i){float*f=F+(size_t)i*w;for(int c=0;c<w;c++)f[c]+=q[c];}}
 free(F);free(q);}
void later_less_earlier(int n,int nv,const int*rv,float a,float b,const float*x,float*y){
 memset(y,0,(size_t)n*nv*4);int P=4;
 #pragma omp parallel for schedule(static,1)
 for(int p=0;p<P;p++){int L=nv*p/P,H=nv*(p+1)/P;if(H>L){side(n,nv,rv,a,b,x,y,0,L,H);side(n,nv,rv,a,b,x,y,1,L,H);}}}
