/* AUDIT BANNER 2026-12-27: BUG FIXED 2026-12-27: r0=0 case now handled via j≥1 (previously skipped whole M, contradicting 'ALL'). Finite range only. Audit D6. */
// qm5.c -- enumerate ALL quasi-miss solutions  m*sigma(M) = (2m-1)M + r
// (M odd deficient, m >= MIND, r <= RMAX), classify by a1 = v3(M), and verify:
//   (F2)  r ≡ m*sigma(M1) (mod 3)                 when 3 | M
//   (F10) 3^{a1} | m*sigma(M1) + 2r
//   (F13) q*M1 + 3r = t*sigma(3^{a1}) with t = (m*sigma(M1)+2r)/3^{a1}
//   (B)   a1=1:  beta := (3*M1 - 2*sigma(M1)) == d/2,  2m*beta = 3*M1 - r
//   beta ≡ r (mod 3) for a1=1, m ≡ 1 (mod 3) in RE regime
// Prints (a1 x r) counts and dumps all hits for r in {5,7,11} (any m, any a1).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
static u32 *sig; static u64 X;
static int ispr(u64 n){ if(n<2) return 0; if(n%2==0) return n==2; for(u64 d=3;d*d<=n;d+=2) if(n%d==0) return 0; return 1; }
int main(int argc,char**argv){
  X=strtoull(argv[1],0,10); int RMAX=atoi(argv[2]); int MIND=atoi(argv[3]);
  u64 H=(X+1)/2; sig=calloc(H,4);
  if(!sig){ fprintf(stderr,"alloc fail\n"); return 1; }
  for(u64 i=0;i<H;i++) sig[i]=1;
  for(u64 d=3;d<X;d+=2){ u32 du=(u32)d; for(u64 t=d;t<X;t+=2*d) sig[(t-1)/2]+=du; }
  u64 cnt[16][64]; for(int a=0;a<16;a++) for(int r=0;r<64;r++) cnt[a][r]=0;
  u64 tot=0, badF2=0, badF10=0, badF13=0, badB=0, badB3=0, badRE=0, m1r=0, m2r=0;
  for(u64 i=1;i<H;i++){
    u64 M=2*i+1; if(M>=X) break;
    u64 s=sig[i]; if(2*M<=s) continue;         // deficient
    u64 d=2*M-s;
    u64 r0=M%d;
    u64 m0=(M-r0)/d;
    // AUDIT FIX 2026-12-27: r0==0 case handled via j>=1 (r=d*j hits {5,7,11} possible);
    // previously the whole M was skipped (incomplete enumeration as claimed "ALL").
    u64 j0=(r0==0)?1:0;
    for(u64 j=j0;j<=m0;j++){
      u64 r=r0+d*j; if(r>(u64)RMAX) break;
      u64 m=m0-j; if(m<MIND) break;
      tot++;
      // a1 = v3(M), M1 = M/3^a1
      u64 a1=0,M1=M; while(M1%3==0){M1/=3;a1++;}
      if(a1<16 && r<64) cnt[a1][r]++;
      if(m==1 && (r==5||r==7||r==11)) m1r++;
      if(m==2 && (r==5||r==7||r==11)) m2r++;
      if(r==5||r==7||r==11){
        printf("HIT r=%llu  M=%llu m=%llu d=%llu a1=%llu q=%llu qprime=%d\n",
          (unsigned long long)r,(unsigned long long)M,(unsigned long long)m,
          (unsigned long long)d,(unsigned long long)a1,(unsigned long long)(2*m-1),ispr(2*m-1));
      }
      if(a1>=1){
        u64 s1=sig[(M1-1)/2];                   // sigma(M1)
        // F2: r ≡ m sigma(M1) (mod 3)
        if((m*s1)%3 != r%3) badF2++;
        // F10: 3^{a1} | m sigma(M1) + 2r
        u64 p3=1; for(u64 k=0;k<a1;k++) p3*=3;
        u64 f10=m*s1+2*r;
        if(f10%p3) badF10++;
        // F13: qM1 + 3r = t sigma(3^{a1});  t = f10/3^{a1}
        u64 q=2*m-1;
        u64 sig3=(p3*3-1)/2;                    // sigma(3^{a1})
        if((f10%p3)==0){ u64 t=f10/p3; if(q*M1+3*r != t*sig3) badF13++; }
        // (B) a1=1 beta-identities
        if(a1==1){
          u64 b=3*M1-2*s1;                      // beta
          if(2*b!=d) badB++;                    // d = 2 beta exactly
          if(2*m*b != 3*M1-r) badB++;
          if(b%3 != r%3) badB3++;               // beta ≡ r (mod 3) when m≡1 (mod 3)?
          if(m%3==1 && b%3 != r%3) badRE++;     // record real failures of beta≡r
        }
      }
    }
  }
  printf("\nquasi-miss solutions (m>=%d, r<=%d), M<%llu : %llu\n",MIND,RMAX,(unsigned long long)X,(unsigned long long)tot);
  printf("m=1 with r in {5,7,11}: %llu   m=2 with r in {5,7,11}: %llu\n",
     (unsigned long long)m1r,(unsigned long long)m2r);
  printf("(F2) fails: %llu   (F10) fails: %llu   (F13) fails: %llu\n",
     (unsigned long long)badF2,(unsigned long long)badF10,(unsigned long long)badF13);
  printf("(B) d=2beta / 2m*beta identities fail: %llu   beta≡r(3) fails: %llu  (of which m≡1(3): %llu)\n",
     (unsigned long long)badB,(unsigned long long)badB3,(unsigned long long)badRE);
  printf("\n(a1 x r) counts, r odd <= %d:\n     ",RMAX<41?RMAX:41);
  for(int r=1;r<=40&&r<=RMAX;r+=2) printf("%5d",r);
  printf("\n");
  for(int a=1;a<10;a++){
    int any=0; for(int r=1;r<=40&&r<=RMAX;r+=2) if(cnt[a][r]) any=1;
    if(!any) continue;
    printf("a1=%d ",a);
    for(int r=1;r<=40&&r<=RMAX;r+=2) printf("%5llu",(unsigned long long)cnt[a][r]);
    printf("\n");
  }
  return 0;
}
