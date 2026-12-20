// corank over F_p of M_n = L(H_n)+I (divisor graph on 2..n). usage: rankp n p1 p2 ...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint32_t inv(uint32_t a,uint32_t p){int64_t t=0,nt=1,r=p,nr=a;while(nr){int64_t q=r/nr,x;x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return (uint32_t)((t%(int64_t)p+p)%p);}
int main(int argc,char**argv){int n=atoi(argv[1]);int m=n-1;
 int32_t *base=calloc((size_t)m*m,4);
 for(int i=2;i<=n;i++)for(int j=2*i;j<=n;j+=i){base[(i-2)*m+(j-2)]=-1;base[(j-2)*m+(i-2)]=-1;}
 for(int i=0;i<m;i++){int d=0;for(int j=0;j<m;j++)if(base[i*m+j])d++;base[i*m+i]=d+1;}
 uint32_t *A=malloc((size_t)m*m*4);
 printf("%d",n);
 for(int a=2;a<argc;a++){uint32_t p=atoi(argv[a]);
  for(size_t k=0;k<(size_t)m*m;k++){int32_t v=base[k]%(int32_t)p;if(v<0)v+=p;A[k]=v;}
  int r=0;
  for(int c=0;c<m&&r<m;c++){int piv=-1;for(int i=r;i<m;i++)if(A[(size_t)i*m+c]){piv=i;break;}
   if(piv<0)continue;
   if(piv!=r)for(int j=0;j<m;j++){uint32_t t=A[(size_t)r*m+j];A[(size_t)r*m+j]=A[(size_t)piv*m+j];A[(size_t)piv*m+j]=t;}
   uint32_t iv=inv(A[(size_t)r*m+c],p);uint32_t*R=A+(size_t)r*m;
   for(int j=c;j<m;j++)R[j]=(uint64_t)R[j]*iv%p;
   for(int i=r+1;i<m;i++){uint32_t f=A[(size_t)i*m+c];if(!f)continue;uint32_t g=p-f;uint32_t*Q=A+(size_t)i*m;
    for(int j=c;j<m;j++)Q[j]=(Q[j]+(uint64_t)g*R[j])%p;}
   r++;}
  printf(" %d",m-r);}
 printf("\n");return 0;}
