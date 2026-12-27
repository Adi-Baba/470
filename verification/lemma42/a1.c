/* AUDIT BANNER 2026-12-27: OK derivation; latent bug: freq[4096] overflows if RMAX>4095 (unchecked argv) — guard before use. Audit D1. */
// a1.c -- dedicated scan of the a1 = v3(M) = 1 sub-case of the quasi-miss equation
//   m*sigma(M) = (2m-1)*M + r,   M odd deficient, m >= 3.
// For a1 = 1: M = 3n, 3∤n, sigma(M) = 4 sigma(n), d(M) = 2 beta, beta = 3n - 2 sigma(n).
// The equation is equivalent to:  r ≡ 3n (mod 2 beta),  m = (3n - r)/(2 beta).
// So this scans ALL a1=1 solutions with r <= RMAX, M = 3n < 3N, no factoring needed.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10);           // scan n < N  (M = 3n < 3N)
  int RMAX=atoi(argv[2]);                 // r <= RMAX
  u64 H=(N+1)/2; u32 *sig=calloc(H,4);
  if(!sig){ fprintf(stderr,"alloc fail\n"); return 1; }
  for(u64 i=0;i<H;i++) sig[i]=1;
  for(u64 d=3;d<N;d+=2){ u32 du=(u32)d; for(u64 t=d;t<N;t+=2*d) sig[(t-1)/2]+=du; }
  u64 total=0; u64 freq[4096], bestm[4096], exn[4096], exm[4096], exb[4096];
  for(int i=0;i<4096;i++){ freq[i]=0; bestm[i]=0; exn[i]=0; exm[i]=0; exb[i]=0; }
  for(u64 i=1;i<H;i++){
    u64 n=2*i+1; if(n>=N) break;
    if(n%3==0) continue;                  // 3∤n needed for a1=1
    u64 s=sig[i];                         // sigma(n)
    if(3*n <= 2*s) continue;              // beta = 3n - 2sigma(n) >= 1  (M=3n deficient)
    u64 b=3*n-2*s;
    u64 t3=3*n;
    u64 r0=t3%(2*b);
    if((r0&1)==0) continue;               // r must be odd (3n and 2m*beta parity)
    u64 m0=(t3-r0)/(2*b);
    for(u64 j=0;j<=m0;j++){
      u64 r=r0+2*b*j; if(r>(u64)RMAX) break;
      u64 m=m0-j; if(m<3) break;
      total++; freq[r]++;
      if(!exn[r]){ exn[r]=n; exm[r]=m; exb[r]=b; }
      if(!bestm[r]||m<bestm[r]) bestm[r]=m;
    }
  }
  printf("a1=1 quasi-miss solutions, M=3n < %llu, r <= %d, m >= 3\n",(unsigned long long)(3*N),RMAX);
  printf("total solutions: %llu\n\n",(unsigned long long)total);
  printf("  r : count  : min_m  : first example (n, m, beta)\n");
  for(int r=1;r<=RMAX;r+=2){
    if(freq[r]) printf("%3d : %6llu : %6llu : n=%llu m=%llu beta=%llu\n",
        r,(unsigned long long)freq[r],(unsigned long long)bestm[r],
        (unsigned long long)exn[r],(unsigned long long)exm[r],(unsigned long long)exb[r]);
    else printf("%3d :      0\n",r);
  }
  printf("\ncheck: r=5 count=%llu   r=7 count=%llu   r=11 count=%llu\n",
      (unsigned long long)freq[5],(unsigned long long)freq[7],(unsigned long long)freq[11]);
  return 0;
}
