// events in order of time. full: every hop. kept: only hops that cross each gate inside it. re/im
#include <math.h>
#include <stdlib.h>
#include <string.h>
#define B 4096
void run(int n,const float*t,const float*x,const float*jr,const float*ji,float a,float b,int K,const float*T,const float*mid,const float*G,float*out){
 float*fr=out,*fi=out+n,*kr=out+2*n,*ki=out+3*n;               // out: arrows; s: start + stop weight * arrow
 float*s=calloc(4*(size_t)n,4);int*cell=malloc(4*n);
 for(int i=0;i<n;i++){int c=0;while(c<K&&t[i]>=T[c])c++;cell[i]=c;}
 double*acc=calloc(4*(size_t)n,8);
 for(int lo=0;lo<n;lo+=B){int hi=lo+B<n?lo+B:n;
  #pragma omp parallel for schedule(dynamic,64)
  for(int j=lo;j<hi;j++){                                        // from all earlier blocks
   double A[4]={0,0,0,0};
   for(int p=0;p<lo;p+=B){int q=p+B; 
    int same=cell[p]==cell[j]; float r0=0,r1=0,r2=0,r3=0;const float tj=t[j],xj=x[j];
    if(same){
     #pragma omp simd reduction(+:r0,r1,r2,r3)
     for(int i=p;i<q;i++){float w=fabsf(xj-x[i])<tj-t[i]?1.f:0.f;r0+=w*s[i];r1+=w*s[i+n];r2+=w*s[i+2*n];r3+=w*s[i+3*(size_t)n];}
    }else for(int c0=cell[p],e=p;e<q;){int f=e;c0=cell[e];while(f<q&&cell[f]==c0)f++;
     if(c0==cell[j]){
      #pragma omp simd reduction(+:r0,r1,r2,r3)
      for(int i=e;i<f;i++){float w=fabsf(xj-x[i])<tj-t[i]?1.f:0.f;r0+=w*s[i];r1+=w*s[i+n];r2+=w*s[i+2*n];r3+=w*s[i+3*(size_t)n];}
     }else{int g=c0,h=cell[j]-1;float Tg=T[g],Th=T[h],mg=mid[g],mh=mid[h],Gg=G[g],Gh=G[h];  // first and last gate crossed; equal gates on a line: those between follow
      #pragma omp simd reduction(+:r0,r1,r2,r3)
      for(int i=e;i<f;i++){float d=tj-t[i],y=xj-x[i];float w=fabsf(y)<d?1.f:0.f;float v=y/(d+1e-30f);
       float ok=(fabsf(x[i]+v*(Tg-t[i])-mg)<=Gg)&(fabsf(x[i]+v*(Th-t[i])-mh)<=Gh)?w:0.f;
       r0+=w*s[i];r1+=w*s[i+n];r2+=ok*s[i+2*n];r3+=ok*s[i+3*(size_t)n];}}
     e=f;}
    A[0]+=r0;A[1]+=r1;A[2]+=r2;A[3]+=r3;}
   for(int k=0;k<4;k++)acc[j+k*(size_t)n]=A[k];}
  for(int j=lo;j<hi;j++){double*A=acc;                           // inside the block, in order
   float q0=0,q1=0,q2=0,q3=0;const float tj=t[j],xj=x[j];int cj=cell[j];
   if(cell[lo]==cj){
    #pragma omp simd reduction(+:q0,q1,q2,q3)
    for(int i=lo;i<j;i++){float w=fabsf(xj-x[i])<tj-t[i]?1.f:0.f;q0+=w*s[i];q1+=w*s[i+n];q2+=w*s[i+2*n];q3+=w*s[i+3*(size_t)n];}
   }else for(int i=lo;i<j;i++){float d=tj-t[i],y=xj-x[i];if(!(fabsf(y)<d))continue;q0+=s[i];q1+=s[i+n];int ok=1;
     for(int g=cell[i];g<cj;g++)ok&=fabsf(x[i]+y/d*(T[g]-t[i])-mid[g])<=G[g];
     if(ok){q2+=s[i+2*n];q3+=s[i+3*(size_t)n];}}
   fr[j]=a*(A[j]+q0);fi[j]=a*(A[j+(size_t)n]+q1);kr[j]=a*(A[j+2*(size_t)n]+q2);ki[j]=a*(A[j+3*(size_t)n]+q3);
   s[j]=jr[j]+b*fr[j];s[j+n]=ji[j]+b*fi[j];s[j+2*(size_t)n]=jr[j]+b*kr[j];s[j+3*(size_t)n]=ji[j]+b*ki[j];}
 }
 free(s);free(cell);free(acc);}
