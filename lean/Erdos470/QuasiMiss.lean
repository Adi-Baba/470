import Erdos470.Sigma
import Mathlib.Data.Int.ModEq

/-!
# The quasi-miss equation `m·σ(M) = (2m−1)M + r`

This is the equation of `18_gap6.md §1`: with `m = (q+1)/2` (so `q = 2m − 1`) and
`r = E(Mq)/2`, the tiny-pair condition `E(Mq) = 2r` is equivalent to

```
M = m·d + r ,   σ(M) = d·q + 2r ,   d := 2M − σ(M) ,   q = 2m − 1 .
```

Proved here (no `sorry`):

* `quasiMiss_deficiency` — `m·(2M − σ(M)) = M − r`: the family is parameterised by the
  deficiency alone;
* `quasiMiss_decomp` — `M = m·d + r` with `d = deficiency M ≥ 0`;
* `residue_odd_of_even_deficiency` — `18_gap6.md` Lemma 2.1: `M` odd with `d(M)` even
  forces `r` odd;
* `corollary_3_3` — if `3 ∣ M` and `3 ∣ (M − r)` then `3 ∣ r` (this is what leaves
  Lemma 4.2 as the only obstruction);
* the `a₁ = 1` block (`beta`, `a1_deficiency`, `a1_residue`, `a1_master`): for
  `M = 3n` with `3 ∤ n` the deficiency is `2β` with `β = 3n − 2σ(n)`, the residue obeys
  `2β ∣ 3n − r`, and the master equation is `4m·σ(n) = 3(2m−1)n + r`
  (`19_lemma42b.md §4`).

Also proved here (the two congruence lemmas of `19_lemma42b.md §0.1`):

* `divisor_congr` (F1) — `d(M) + σ(M/p^{v_p(M)}) ≡ 0 (mod p)`;
* `residue_congr` (F2) — for `3^{a+1} ∣ M`, `r ≡ m·σ(M/3^a) (mod 3)`.

The original skeleton of F1 had the factorization arguments swapped
(`Nat.factorization p M` instead of `M.factorization p`); this is corrected in the
statement below.  Both proofs use only multiplicativity of `σ` and the geometric
sum identity for `σ(p^a)`.
-/
namespace Erdos470

/-- The quasi-miss equation forces `m · (2M − σ(M)) = M − r`. -/
theorem quasiMiss_deficiency {M r m : ℕ} (h : QuasiMiss M r m) (hm : 0 < m) :
    (m : ℤ) * deficiency M = (M : ℤ) - (r : ℤ) := by
  rcases h with ⟨_, hq⟩
  have hm' : (m : ℤ) * (sigma M : ℤ) = ((2 * m - 1 : ℕ) : ℤ) * (M : ℤ) + (r : ℤ) := by
    exact_mod_cast hq
  have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]
    simp [Nat.cast_mul]
  rw [hm2] at hm'
  unfold deficiency
  ring_nf
  linarith

/-- `M = m·d + r` with `d` the deficiency of `M` (assumed non-negative, i.e. `M` deficient). -/
theorem quasiMiss_decomp {M r m : ℕ} (h : QuasiMiss M r m) (hm : 0 < m)
    (hdef : 0 ≤ deficiency M) :
    ∃ d : ℕ, M = m * d + r ∧ (deficiency M : ℤ) = (d : ℕ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (deficiency M : ℤ) = (d : ℕ) :=
    ⟨Int.toNat (deficiency M), (Int.toNat_of_nonneg hdef).symm⟩
  refine ⟨d, ?_, hd⟩
  have hkey := quasiMiss_deficiency h hm
  have hnat : (m : ℤ) * (d : ℕ) = (M : ℤ) - (r : ℤ) := by simpa [hd] using hkey
  omega

/-- `18_gap6.md` Lemma 2.1: `M` odd with `d(M)` even forces `r` odd. -/
theorem residue_odd_of_even_deficiency {M r m : ℕ} (h : QuasiMiss M r m) (hm : 0 < m)
    (hM : Odd M) (hdef : 0 ≤ deficiency M) (hd : Even (deficiency M)) : Odd r := by
  obtain ⟨d, hdecomp, hde⟩ := quasiMiss_decomp h hm hdef
  obtain ⟨k, hk⟩ := hd
  obtain ⟨t, ht⟩ := hM
  have hk0 : 0 ≤ k := by omega
  have hcast : (k : ℤ) = (Int.toNat k : ℤ) := (Int.toNat_of_nonneg hk0).symm
  have hkn : d = Int.toNat k + Int.toNat k := by
    rw [hde, hcast, hcast] at hk
    exact_mod_cast hk
  rw [hdecomp, hkn] at ht
  ring_nf at ht
  refine ⟨t - m * Int.toNat k, ?_⟩
  omega

/-- Corollary 3.3 of `18_gap6.md`: `3 ∣ M` and `3 ∣ (M − r)` force `3 ∣ r`.

The hypothesis `r ≤ M` is automatic in the application: `M = m·d + r` with `d ≥ 0`. -/
theorem corollary_3_3 {M r : ℕ} (hM : (3 : ℕ) ∣ M) (hle : r ≤ M)
    (hmr : (3 : ℕ) ∣ (M - r)) : (3 : ℕ) ∣ r := by
  obtain ⟨b, hb⟩ := hmr
  have h1 : M - r + r = M := by omega
  rw [hb] at h1
  rw [add_comm (3 * b) r, Nat.mul_comm 3 b] at h1
  have hd : (3 : ℕ) ∣ r + b * 3 := by
    rw [h1]
    exact hM
  exact (Nat.dvd_add_iff_left (dvd_mul_left 3 b)).mpr hd

/-! ## The `a₁ = 1` reduction (`19_lemma42b.md §4`) -/

/-- `β = 3n − 2σ(n)`: half the deficiency of `M = 3n`. -/
def beta (n : ℕ) : ℤ := 3 * n - 2 * (sigma n : ℤ)

/-- `a₁ = 1`: for `M = 3n` with `3 ∤ n` the deficiency of `M` is `2β`. -/
theorem a1_deficiency {n : ℕ} (hn : ¬ (3 ∣ n)) :
    (deficiency (3 * n) : ℤ) = 2 * beta n := by
  have h3 := congrArg (fun x : ℕ => (x : ℤ)) (sigma_three_mul hn)
  unfold deficiency beta
  push_cast at h3 ⊢
  linarith

/-- `a₁ = 1`: the residue satisfies `2β ∣ 3n − r`, i.e. `r ≡ 3n (mod 2β)`. -/
theorem a1_residue {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hm : 0 < m)
    (hn : ¬ (3 ∣ n)) :
    (2 : ℤ) * beta n ∣ (3 * n : ℤ) - (r : ℤ) := by
  have hkey := quasiMiss_deficiency h hm
  rw [a1_deficiency hn] at hkey
  refine ⟨(m : ℤ), ?_⟩
  push_cast at hkey
  linarith

/-- `a₁ = 1`: the master equation `4m·σ(n) = 3(2m−1)n + r` (`19_lemma42b.md §4`). -/
theorem a1_master {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n)) :
    4 * m * sigma n = 3 * (2 * m - 1) * n + r := by
  rcases h with ⟨_, hm⟩
  rw [sigma_three_mul hn] at hm
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

/-- For a prime `p`, `p` divides `σ(p^a) − 1`: the remaining terms of the geometric sum
are all multiples of `p`. -/
theorem dvd_sigma_prime_pow_sub_one {p a : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ (sigma (p ^ a) : ℤ) - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hstep : sigma (p ^ (a + 1)) = sigma (p ^ a) + p ^ (a + 1) := by
        rw [sigma_prime_pow_sum hp, sigma_prime_pow_sum hp]
        conv_lhs => rw [Finset.sum_range_succ]
      have hcast : ((sigma (p ^ (a + 1)) : ℤ) - 1)
          = ((sigma (p ^ a) : ℤ) - 1) + (p : ℤ) ^ (a + 1) := by
        rw [hstep]
        push_cast
        ring
      rw [hcast]
      exact dvd_add ih ⟨(p : ℤ) ^ a, by rw [pow_succ']⟩

/-- F1 of `19_lemma42b.md §0.1` (needs `σ` multiplicative in the packaged form). -/
theorem divisor_congr {M r m : ℕ} (h : QuasiMiss M r m) {p : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hpm : p ∣ M) :
    ((deficiency M : ℤ) + (sigma (M / p ^ M.factorization p) : ℤ)) % p = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  have hMne : M ≠ 0 := Nat.pos_iff_ne_zero.mp hM
  have hproj : p ^ M.factorization p * (M / p ^ M.factorization p) = M := by
    simpa using Nat.ordProj_mul_ordCompl_eq_self M p
  have hcop : Nat.Coprime (p ^ M.factorization p) (M / p ^ M.factorization p) := by
    simpa using Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hMne)
  have hsigma : sigma M
      = sigma (p ^ M.factorization p) * sigma (M / p ^ M.factorization p) := by
    conv_lhs => rw [← hproj]
    rw [sigma_mul_of_coprime hcop]
  have hkey : ((deficiency M : ℤ) + (sigma (M / p ^ M.factorization p) : ℤ))
      = (2 * M : ℤ) - (((sigma (p ^ M.factorization p) : ℤ) - 1)
          * (sigma (M / p ^ M.factorization p) : ℤ)) := by
    unfold deficiency
    rw [hsigma]
    push_cast
    ring
  rw [hkey]
  have h1 : (p : ℤ) ∣ (2 * M : ℤ) :=
    dvd_mul_of_dvd_right (by exact_mod_cast hpm : (p : ℤ) ∣ (M : ℤ)) 2
  have h2 : (p : ℤ) ∣ (((sigma (p ^ M.factorization p) : ℤ) - 1)
      * (sigma (M / p ^ M.factorization p) : ℤ)) :=
    dvd_mul_of_dvd_left (dvd_sigma_prime_pow_sub_one hp) _
  exact dvd_sub h1 h2

/-- F2 of `19_lemma42b.md §0.1`, restricted to `p = 3`. -/
theorem residue_congr {M r m : ℕ} (h : QuasiMiss M r m) {a : ℕ} (ha : 3 ^ (a + 1) ∣ M) :
    (r : ℤ) % 3 = (m * (sigma (M / 3 ^ a) : ℤ)) % 3 := by
  obtain ⟨hMne, heq⟩ := h
  have hMpos : 0 < M := Nat.pos_of_ne_zero hMne
  set v := M.factorization 3 with hv
  set u := M / 3 ^ v with hu
  have hproj : 3 ^ v * u = M := by
    simpa [hu, hv] using Nat.ordProj_mul_ordCompl_eq_self M 3
  have hcop : Nat.Coprime (3 ^ v) u := by
    simpa [hu, hv] using
      (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_three hMne))
  have hav : a ≤ v := by
    have hle : a + 1 ≤ v := by
      rw [hv]
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hMne).mp ha
    omega
  have hdiv : M / 3 ^ a = 3 ^ (v - a) * u := by
    rw [← hproj]
    have hpv : (3 : ℕ) ^ v = 3 ^ a * 3 ^ (v - a) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hav]
    rw [hpv, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity : (0 : ℕ) < 3 ^ a)]
  have hcop2 : Nat.Coprime (3 ^ (v - a)) u := by
    simpa [hu] using
      (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_three hMne))
  have hσM : (sigma M : ℤ) = (sigma (3 ^ v) : ℤ) * (sigma u : ℤ) := by
    rw [← hproj, sigma_mul_of_coprime hcop]
    push_cast
    ring
  have hσMa : (sigma (M / 3 ^ a) : ℤ) = (sigma (3 ^ (v - a)) : ℤ) * (sigma u : ℤ) := by
    rw [hdiv, sigma_mul_of_coprime hcop2]
    push_cast
    ring
  have hsig1 : Int.ModEq 3 (sigma (3 ^ v) : ℤ) 1 := by
    rw [Int.modEq_iff_dvd]
    have hd := dvd_sigma_prime_pow_sub_one Nat.prime_three (a := v)
    rwa [show (1 : ℤ) - (sigma (3 ^ v) : ℤ) = -((sigma (3 ^ v) : ℤ) - 1) by ring,
      Int.dvd_neg]
  have hsig2 : Int.ModEq 3 (sigma (3 ^ (v - a)) : ℤ) 1 := by
    rw [Int.modEq_iff_dvd]
    have hd := dvd_sigma_prime_pow_sub_one Nat.prime_three (a := v - a)
    rwa [show (1 : ℤ) - (sigma (3 ^ (v - a)) : ℤ)
        = -((sigma (3 ^ (v - a)) : ℤ) - 1) by ring, Int.dvd_neg]
  have hsig : Int.ModEq 3 (sigma M : ℤ) (sigma (M / 3 ^ a) : ℤ) := by
    rw [hσM, hσMa]
    exact (hsig1.mul_right (sigma u : ℤ)).trans
      ((hsig2.symm).mul_right (sigma u : ℤ))
  have heqZ : (m : ℤ) * (sigma M : ℤ) = ((2 * m - 1 : ℕ) : ℤ) * (M : ℤ) + (r : ℤ) := by
    exact_mod_cast heq
  have h3M : (3 : ℤ) ∣ (M : ℤ) := by
    have h3 : (3 : ℕ) ∣ M := dvd_trans (by norm_num : (3 : ℕ) ∣ 3 ^ (a + 1)) ha
    exact_mod_cast h3
  have hkill : Int.ModEq 3 (((2 * m - 1 : ℕ) : ℤ) * (M : ℤ)) 0 := by
    rw [Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right h3M _
  have h1 : Int.ModEq 3 ((m : ℤ) * (sigma M : ℤ)) (r : ℤ) := by
    rw [heqZ]
    simpa using Int.ModEq.add hkill (Int.ModEq.refl (r : ℤ))
  have h2 : Int.ModEq 3 ((m : ℤ) * (sigma M : ℤ)) ((m : ℤ) * (sigma (M / 3 ^ a) : ℤ)) :=
    hsig.mul_left (m : ℤ)
  exact h1.symm.trans h2

end Erdos470
