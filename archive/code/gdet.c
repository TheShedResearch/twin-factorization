// det mod p of int32 matrix file, for each prime given on stdin; prints det mod p per line
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t pw(uint64_t a,uint64_t e,uint64_t p){uint64_t r=1;a%=p;while(e){if(e&1)r=r*a%p;a=a*a%p;e>>=1;}return r;}
int main(int argc,char**argv){FILE*f=fopen(argv[1],"rb");int32_t m;if(fread(&m,4,1,f)!=1)return 1;int32_t*b=malloc((size_t)m*m*4);if(fread(b,4,(size_t)m*m,f)!=(size_t)m*m)return 1;fclose(f);
 uint64_t*A=malloc((size_t)m*m*8);uint64_t p;
 while(scanf("%lu",&p)==1){for(size_t k=0;k<(size_t)m*m;k++){int64_t v=b[k]%(int64_t)p;if(v<0)v+=p;A[k]=v;}
  uint64_t det=1;int sign=0;
  for(int c=0;c<m;c++){int piv=-1;for(int i=c;i<m;i++)if(A[(size_t)i*m+c]){piv=i;break;}
   if(piv<0){det=0;break;}
   if(piv!=c){for(int j=0;j<m;j++){uint64_t t=A[(size_t)c*m+j];A[(size_t)c*m+j]=A[(size_t)piv*m+j];A[(size_t)piv*m+j]=t;}sign^=1;}
   uint64_t d=A[(size_t)c*m+c];det=det*d%p;uint64_t iv=pw(d,p-2,p);
   for(int i=c+1;i<m;i++){uint64_t fct=A[(size_t)i*m+c]*iv%p;if(!fct)continue;uint64_t g=p-fct;
    for(int j=c;j<m;j++)A[(size_t)i*m+j]=(A[(size_t)i*m+j]+g*A[(size_t)c*m+j])%p;}}
  if(sign&&det)det=p-det;printf("%lu\n",det);}
 return 0;}
