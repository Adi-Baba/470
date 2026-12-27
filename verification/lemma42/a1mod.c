/* AUDIT BANNER 2026-12-27: BUG: minr0 update is a no-op (dead code). Output a1mod_1e8.txt is STALE (older format, not reproducible from this source) — see QUARANTINE.md. Audit D3/E4. */
// a1mod.c -- residue-class diagnostics for the a1=1 bases:
//   for every base (n odd, 3∤n, beta=3n-2sigma(n)>=1, r0=3n mod 2beta, m0=(3n-r0)/(2beta)>=3)
// histogram r0 mod 12, mod 8; and for classes with 3∤r0 list bases (RE-relevant since 3|r -> 3|md).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10);
  u64 H=(N+1)/2; u32 *sig=calloc(H,4);
  for(u64 i=0;i<H;i++) sig[i]=1;
  for(u64 d=3;d<N;d+=2){ u32 du=(u32)d; for(u64 t=d;t<N;t+=2*d) sig[(t-1)/2]+=du; }
  u64 h12[12], h8[8], h24[24]; for(int i=0;i<12;i++)h12[i]=0; for(int i=0;i<8;i++)h8[i]=0; for(int i=0;i<24;i++)h24[i]=0;
  u64 bases=0, minr0[400]; for(int i=0;i<400;i++) minr0[i]=~0ull;
  for(u64 i=1;i<H;i++){
    u64 n=2*i+1; if(n>=N) break;
    if(n%3==0) continue;
    u64 s=sig[i];
    if(3*n <= 2*s) continue;
    u64 b=3*n-2*s;
    u64 r0=(3*n)%(2*b);
    if((r0&1)==0) continue;
    u64 m0=(3*n-r0)/(2*b);
    if(m0<3) continue;
    bases++;
    h12[r0%12]++; h8[r0%8]++; h24[r0%24]++;
    if(r0<400 && (3*n-r0)/(2*b)>=3) { u64 v=r0; if(v<minr0[v]) minr0[v]=v; }
    if(r0<=5000) printf("SMALLCLASS r0=%llu c12=%llu n=%llu beta=%llu m0=%llu\n",
       (unsigned long long)r0,(unsigned long long)(r0%12),(unsigned long long)n,
       (unsigned long long)b,(unsigned long long)m0);
  }
  printf("\nN=%llu  bases=%llu\n",(unsigned long long)N,(unsigned long long)bases);
  printf("r0 mod 12 histogram:\n");
  for(int i=0;i<12;i++) if(i%2) printf("  %2d : %llu\n",i,(unsigned long long)h12[i]);
  printf("r0 mod 8 histogram (odd):\n");
  for(int i=1;i<8;i+=2) printf("  %d : %llu\n",i,(unsigned long long)h8[i]);
  printf("r0 mod 24 histogram (odd):\n");
  for(int i=1;i<24;i+=2) printf("  %2d : %llu\n",i,(unsigned long long)h24[i]);
  return 0;
}
