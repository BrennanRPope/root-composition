// events in order of the first light reading (time less place); rank: each one's place in the order of the second (time plus place).
// arrow at an event = half of all that the earlier ones light joins to it sent; sent = start + stop * arrow, the stop with a sideways part or none.
#include <stdlib.h>
void send_along(int n,const int*rank,const double*jr,const double*ji,double br,double bi,double*fr,double*fi,double*sr,double*si){
 double*R=calloc(n+1,8),*I=calloc(n+1,8);
 for(int j=0;j<n;j++){double a=0,c=0;for(int k=rank[j]-1;k>0;k&=k-1){a+=R[k];c+=I[k];}
  fr[j]=a/2;fi[j]=c/2;sr[j]=jr[j]+br*fr[j]-bi*fi[j];si[j]=ji[j]+br*fi[j]+bi*fr[j];
  for(int k=rank[j];k<=n;k+=k&-k){R[k]+=sr[j];I[k]+=si[j];}}
 free(R);free(I);}
