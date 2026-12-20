// generic corank mod p of a symmetric int matrix from binary file: int32 m, then m*m int32. usage: grank file p1 p2 ...
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t inv(uint32_t a,uint32_t p){int64_t t=0,nt=1,r=p,nr=a;while(nr){int64_t q=r/nr,x;x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return (uint32_t)((t%(int64_t)p+p)%p);}
int main(int argc,char**argv){FILE*f=fopen(argv[1],"rb");int32_t m;fread(&m,4,1,f);int32_t*base=malloc((size_t)m*m*4);fread(base,4,(size_t)m*m,f);fclose(f);
 uint32_t*A=malloc((size_t)m*m*4);
 for(int a=2;a<argc;a++){uint32_t p=atoi(argv[a]);
  for(size_t k=0;k<(size_t)m*m;k++){int64_t v=base[k]%(int64_t)p;if(v<0)v+=p;A[k]=v;}
  int r=0;
  for(int c=0;c<m&&r<m;c++){int piv=-1;for(int i=r;i<m;i++)if(A[(size_t)i*m+c]){piv=i;break;}
   if(piv<0)continue;
   if(piv!=r)for(int j=0;j<m;j++){uint32_t t=A[(size_t)r*m+j];A[(size_t)r*m+j]=A[(size_t)piv*m+j];A[(size_t)piv*m+j]=t;}
   uint32_t iv=inv(A[(size_t)r*m+c],p);uint32_t*R=A+(size_t)r*m;
   for(int j=c;j<m;j++)R[j]=(uint64_t)R[j]*iv%p;
   for(int i=r+1;i<m;i++){uint32_t fct=A[(size_t)i*m+c];if(!fct)continue;uint32_t g=p-fct;uint32_t*Q=A+(size_t)i*m;
    for(int j=c;j<m;j++)Q[j]=(Q[j]+(uint64_t)g*R[j])%p;}
   r++;}
  printf("%d ",m-r);}
 printf("\n");return 0;}
