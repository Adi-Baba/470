import Erdos470.BhvLoc
import Erdos470.PrimForcing
import Erdos470.Fringe
import Mathlib.Tactic.LinearCombination

/-!
Wave-8 W8-E scratch: (ii) pmin=5 fmin closures (m=4,a>=3 and m=7,a>=5),
plus (7,4) f>=2 components (T lower-bound identity, sigma(7^e) location).
Imports integrated BhvLoc (hence Qprime/MasterEq) and Fringe (sigma_ge_self).
All proved, no sorry/admit/native_decide/custom axiom.
-/
namespace Erdos470

/-- Constant bound, m=4: `189/160 + 11/114400 < 31/25`. -/
theorem w805_const_m4 : (189 / 160 + 11 / 114400 : ℚ) < 31 / 25 := by norm_num

/-- Constant bound, m=7: `3159/2548 + 11/980980 < 31/25`. -/
theorem w805_const_m7 : (3159 / 2548 + 11 / 980980 : ℚ) < 31 / 25 := by norm_num

/-- Cross-multiplication for c_{a,4} <= 189/160 when t=3^a >= 27:
`160*(7t) <= 189*2*(3t-1)`, i.e. `0 <= 14t-378`. -/
theorem w805_cross_m4 {t : ℕ} (ht : 27 ≤ t) : 160 * (7 * t) ≤ 189 * 2 * (3 * t - 1) := by
  omega

/-- Cross-multiplication for c_{a,7} <= 3159/2548 when t=3^a >= 243:
`2548*(26t) <= 3159*7*(3t-1)`, i.e. `0 <= 91t-22113`. -/
theorem w805_cross_m7 {t : ℕ} (ht : 243 ≤ t) : 2548 * (26 * t) ≤ 3159 * 7 * (3 * t - 1) := by
  omega

/-- `I(5^α) >= 31/25` for `α >= 2` (ℚ). -/
theorem w805_five_index_ge {α : ℕ} (hα : 2 ≤ α) :
    (31 / 25 : ℚ) ≤ (sigma (5 ^ α) : ℚ) / (5 ^ α : ℚ) := by
  have hp : Nat.Prime 5 := by decide
  have hgeom := prime_pow_sigma_mul hp α
  have hgeom2 : (4 : ℤ) * (sigma (5 ^ α) : ℤ) = 5 * (5 : ℤ) ^ α - 1 := by
    rw [pow_succ] at hgeom
    push_cast at hgeom
    linear_combination hgeom
  have h25 : (25 : ℤ) ≤ (5 : ℤ) ^ α := by
    calc (25 : ℤ) = (5 : ℤ) ^ 2 := by norm_num
      _ ≤ (5 : ℤ) ^ α := pow_le_pow_right₀ (by norm_num) hα
  have hint : (31 : ℤ) * (5 : ℤ) ^ α ≤ 25 * (sigma (5 ^ α) : ℤ) := by
    linarith [hgeom2, h25]
  have hQ : (31 : ℚ) * (5 : ℚ) ^ α ≤ 25 * (sigma (5 ^ α) : ℚ) := by
    have hcast : ((31 * (5 : ℤ) ^ α : ℤ) : ℚ) ≤ ((25 * (sigma (5 ^ α) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hint
    push_cast at hcast
    push_cast
    linarith [hcast]
  have hpos : (0 : ℚ) < (5 : ℚ) ^ α := by positivity
  rw [le_div_iff₀ hpos]
  push_cast
  linarith [hQ]

/-- If `n = 5^α * C` coprimely with `α >= 2`, `C >= 1`, then `I(n) >= 31/25`. -/
theorem w805_index_ge_of_five_split {n C α : ℕ} (hcop : Nat.Coprime (5 ^ α) C)
    (hn : n = 5 ^ α * C) (hα : 2 ≤ α) (hC : 0 < C) :
    (31 / 25 : ℚ) ≤ (sigma n : ℚ) / (n : ℚ) := by
  have hsig : sigma n = sigma (5 ^ α) * sigma C := by
    rw [hn, sigma_mul_of_coprime hcop]
  have hCge : C ≤ sigma C := sigma_ge_self C
  have hCposQ : (0 : ℚ) < (C : ℚ) := by exact_mod_cast hC
  have h1 : (1 : ℚ) ≤ (sigma C : ℚ) / (C : ℚ) := by
    rw [le_div_iff₀ hCposQ]
    have hcast : (C : ℚ) ≤ (sigma C : ℚ) := by exact_mod_cast hCge
    linarith
  have h2 := w805_five_index_ge hα
  have hpos : (0 : ℚ) ≤ (sigma (5 ^ α) : ℚ) / (5 ^ α : ℚ) := by positivity
  have hnQ : (n : ℚ) = (5 ^ α : ℚ) * (C : ℚ) := by
    rw [hn]; push_cast; ring
  calc (31 / 25 : ℚ) ≤ (sigma (5 ^ α) : ℚ) / (5 ^ α : ℚ) := h2
    _ ≤ ((sigma (5 ^ α) : ℚ) / (5 ^ α : ℚ)) * ((sigma C : ℚ) / (C : ℚ)) :=
        le_mul_of_one_le_right hpos h1
    _ = (sigma n : ℚ) / (n : ℚ) := by
        rw [hsig, hnQ]; push_cast; rw [div_mul_div_comm]

/-- **Index upper bound, m=4.** For `a >= 3`, `715 <= n`, `r <= 11`:
`I(n) <= 189/160 + 11/114400` (ℚ). -/
theorem w805_index_le_m4 {a n r : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hn715 : 715 ≤ n) (hnpos : 0 < n) :
    (sigma n : ℚ) / (n : ℚ) ≤ 189 / 160 + 11 / 114400 := by
  obtain ⟨hMne, heq⟩ := h
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn3)
  have hsig : sigma (3 ^ a * n) = sigma (3 ^ a) * sigma n :=
    sigma_mul_of_coprime hcop
  rw [hsig] at heq
  norm_num at heq
  -- heq : 4 * (sigma (3^a) * sigma n) = 7 * (3^a * n) + r
  set t : ℕ := 3 ^ a with ht_def
  set s : ℕ := sigma (3 ^ a) with hs_def
  have ht27 : 27 ≤ t := by
    rw [ht_def]
    have h := pow_le_pow_right₀ (show 1 ≤ 3 by norm_num) ha
    norm_num at h ⊢
    exact h
  have h2s : 2 * s = 3 * t - 1 := by
    have h := sigma_three_pow_two_mul_nat a
    rw [ht_def, hs_def]
    rw [pow_succ] at h
    have h3 : (3 : ℕ) ^ a * 3 = 3 * 3 ^ a := by ring
    omega
  have hs40 : 40 ≤ s := by omega
  have hcross := w805_cross_m4 ht27
  have h2sQ : (2 : ℚ) * (s : ℚ) = 3 * (t : ℚ) - 1 := by
    have h1 : (1 : ℕ) ≤ 3 * t := by omega
    have hcast : ((2 * s : ℕ) : ℚ) = ((3 * t - 1 : ℕ) : ℚ) := by exact_mod_cast h2s
    rw [Nat.cast_sub h1] at hcast
    push_cast at hcast
    linarith
  have hcQ : (160 : ℚ) * (7 * (t : ℚ)) ≤ 189 * (4 * (s : ℚ)) := by
    have hnat : 160 * (7 * t) ≤ 189 * (4 * s) := by omega
    exact_mod_cast hnat
  have hmasterQ : (4 : ℚ) * (s : ℚ) * (sigma n : ℚ) = 7 * (t : ℚ) * (n : ℚ) + (r : ℚ) := by
    have hcast : ((4 * (s * sigma n) : ℕ) : ℚ) = ((7 * (t * n) + r : ℕ) : ℚ) := by
      exact_mod_cast heq
    push_cast at hcast
    linarith [hcast]
  have hrQ : (r : ℚ) ≤ 11 := by exact_mod_cast hr
  have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hsQ : (40 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs40
  have key160 : (160 : ℚ) * (sigma n : ℚ) ≤ 189 * (n : ℚ) + 11 := by
    have hpos4s : (0 : ℚ) < 4 * (s : ℚ) := by linarith
    have hle1 : (4 * (s : ℚ)) * (160 * (sigma n : ℚ)) ≤ (4 * (s : ℚ)) * (189 * (n : ℚ) + 11) := by
      have hstep : (160 : ℚ) * (7 * (t : ℚ)) * (n : ℚ) ≤ 189 * (4 * (s : ℚ)) * (n : ℚ) :=
        mul_le_mul_of_nonneg_right hcQ hnQ
      nlinarith [hmasterQ, hstep, hrQ, hsQ]
    exact le_of_mul_le_mul_left hle1 hpos4s
  have hn715Q : (715 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn715
  have hnposQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
  rw [div_le_iff₀ hnposQ]
  have h11 : (11 : ℚ) / 160 ≤ 11 * (n : ℚ) / 114400 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 114400)]
    nlinarith [hn715Q]
  push_cast
  nlinarith [key160, h11, hn715Q]

/-- **Index upper bound, m=7.** For `a >= 5`, `385 <= n`, `r <= 11`:
`I(n) <= 3159/2548 + 11/980980` (ℚ). -/
theorem w805_index_le_m7 {a n r : ℕ} (ha : 5 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 7) (hr : r ≤ 11) (hn385 : 385 ≤ n) (hnpos : 0 < n) :
    (sigma n : ℚ) / (n : ℚ) ≤ 3159 / 2548 + 11 / 980980 := by
  obtain ⟨hMne, heq⟩ := h
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn3)
  have hsig : sigma (3 ^ a * n) = sigma (3 ^ a) * sigma n :=
    sigma_mul_of_coprime hcop
  rw [hsig] at heq
  norm_num at heq
  set t : ℕ := 3 ^ a with ht_def
  set s : ℕ := sigma (3 ^ a) with hs_def
  have ht243 : 243 ≤ t := by
    rw [ht_def]
    have h := pow_le_pow_right₀ (show 1 ≤ 3 by norm_num) ha
    norm_num at h ⊢
    exact h
  have h2s : 2 * s = 3 * t - 1 := by
    have h := sigma_three_pow_two_mul_nat a
    rw [ht_def, hs_def]
    rw [pow_succ] at h
    omega
  have hs364 : 364 ≤ s := by omega
  have hcross := w805_cross_m7 ht243
  have h2sQ : (2 : ℚ) * (s : ℚ) = 3 * (t : ℚ) - 1 := by
    have h1 : (1 : ℕ) ≤ 3 * t := by omega
    have hcast : ((2 * s : ℕ) : ℚ) = ((3 * t - 1 : ℕ) : ℚ) := by exact_mod_cast h2s
    rw [Nat.cast_sub h1] at hcast
    push_cast at hcast
    linarith
  have hcQ : (2548 : ℚ) * (13 * (t : ℚ)) ≤ 3159 * (7 * (s : ℚ)) := by
    have hnat : 2548 * (13 * t) ≤ 3159 * (7 * s) := by omega
    exact_mod_cast hnat
  have hmasterQ : (7 : ℚ) * (s : ℚ) * (sigma n : ℚ) = 13 * (t : ℚ) * (n : ℚ) + (r : ℚ) := by
    have hcast : ((7 * (s * sigma n) : ℕ) : ℚ) = ((13 * (t * n) + r : ℕ) : ℚ) := by
      exact_mod_cast heq
    push_cast at hcast
    linarith [hcast]
  have hrQ : (r : ℚ) ≤ 11 := by exact_mod_cast hr
  have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hsQ : (364 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs364
  have key2548 : (2548 : ℚ) * (sigma n : ℚ) ≤ 3159 * (n : ℚ) + 11 := by
    have hpos7s : (0 : ℚ) < 7 * (s : ℚ) := by linarith
    have hle1 : (7 * (s : ℚ)) * (2548 * (sigma n : ℚ))
        ≤ (7 * (s : ℚ)) * (3159 * (n : ℚ) + 11) := by
      have hstep : (2548 : ℚ) * (13 * (t : ℚ)) * (n : ℚ) ≤ 3159 * (7 * (s : ℚ)) * (n : ℚ) :=
        mul_le_mul_of_nonneg_right hcQ hnQ
      nlinarith [hmasterQ, hstep, hrQ, hsQ]
    exact le_of_mul_le_mul_left hle1 hpos7s
  have hn385Q : (385 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn385
  have hnposQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
  rw [div_le_iff₀ hnposQ]
  have h11 : (11 : ℚ) / 2548 ≤ 11 * (n : ℚ) / 980980 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 980980)]
    nlinarith [hn385Q]
  push_cast
  nlinarith [key2548, h11, hn385Q]

/-- **Closure (m=4 slice).** `a>=3`, `QuasiMiss (3^a*n) r 4`, `r<=11`, `n>=715`,
`n = 5^α*C` coprimely with `α>=2`, `C>=1` is impossible. -/
theorem w805_cell_m4_false {a n r C α : ℕ} (ha : 3 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 4) (hr : r ≤ 11) (hn715 : 715 ≤ n)
    (hcop : Nat.Coprime (5 ^ α) C) (hn : n = 5 ^ α * C) (hα : 2 ≤ α) (hC : 0 < C) :
    False := by
  have hnpos : 0 < n := by omega
  have hge := w805_index_ge_of_five_split hcop hn hα hC
  have hle := w805_index_le_m4 ha hn3 h hr hn715 hnpos
  have hlt := w805_const_m4
  linarith

/-- **Closure (m=7 slice).** `a>=5`, `QuasiMiss (3^a*n) r 7`, `r<=11`, `n>=385`,
`n = 5^α*C` coprimely with `α>=2`, `C>=1` is impossible. -/
theorem w805_cell_m7_false {a n r C α : ℕ} (ha : 5 ≤ a) (hn3 : ¬ (3 ∣ n))
    (h : QuasiMiss (3 ^ a * n) r 7) (hr : r ≤ 11) (hn385 : 385 ≤ n)
    (hcop : Nat.Coprime (5 ^ α) C) (hn : n = 5 ^ α * C) (hα : 2 ≤ α) (hC : 0 < C) :
    False := by
  have hnpos : 0 < n := by omega
  have hge := w805_index_ge_of_five_split hcop hn hα hC
  have hle := w805_index_le_m7 ha hn3 h hr hn385 hnpos
  have hlt := w805_const_m7
  linarith

/-- **(7,4) T lower-bound identity (pure ℤ algebra).** With
`R = 4(7U-1)(lV-1)+12r(l-1)`, `B = 84UV-12(7U+lV-1)`:
`3R - l*B = 12(l-1)(lV+7U-1+3r)`. Hence `T=R/B > l/3` whenever `B>0`, `l>1`:
the lower endpoint of the T-interval never excludes (7,4) solutions. -/
theorem w805_T_lower_id {l U V r : ℤ} :
    3 * (4 * (7 * U - 1) * (l * V - 1) + 12 * r * (l - 1))
      - l * (84 * U * V - 12 * (7 * U + l * V - 1))
    = 12 * (l - 1) * (l * V + 7 * U - 1 + 3 * r) := by ring

/-- **(7,4) location: `σ(7^e) ∣ 3^a * l^f + r`.** For a quasi-miss
`M = 3^a * (7^e * l^f)` at m=4 with distinct primes `7,l ≠ 3`. -/
theorem w805_sigma7_dvd {a l e f r : ℕ} (hl : l.Prime) (h7l : l ≠ 7) (hl3 : l ≠ 3)
    (h : QuasiMiss (3 ^ a * (7 ^ e * l ^ f)) r 4) :
    sigma (7 ^ e) ∣ 3 ^ a * l ^ f + r := by
  have hp7 : Nat.Prime 7 := by decide
  have h3n : ¬ (3 ∣ 7 ^ e * l ^ f) := by
    intro hd
    rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
    · have h37 : (3 : ℕ) ∣ 7 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
      norm_num at h37
    · have h3l : (3 : ℕ) ∣ l := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
      exact hl3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h3l).symm
  have hcop3 : Nat.Coprime (3 ^ a) (7 ^ e * l ^ f) :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three h3n)
  have hcop7l : Nat.Coprime (7 ^ e) (l ^ f) :=
    ((Nat.coprime_primes hp7 hl).mpr (Ne.symm h7l)).pow e f
  obtain ⟨hMne, heq⟩ := h
  have hsig : sigma (3 ^ a * (7 ^ e * l ^ f))
      = sigma (3 ^ a) * (sigma (7 ^ e) * sigma (l ^ f)) := by
    rw [sigma_mul_of_coprime hcop3, sigma_mul_of_coprime hcop7l]
  rw [hsig] at heq
  norm_num at heq
  -- heq : 4 * (sigma (3^a) * (sigma (7^e) * sigma (l^f))) = 7 * (3^a * (7^e * l^f)) + r
  have hdvd1 : sigma (7 ^ e) ∣ 7 * 3 ^ a * (7 ^ e * l ^ f) + r := by
    have h1 : sigma (7 ^ e) ∣ sigma (7 ^ e) * sigma (l ^ f) := dvd_mul_right _ _
    have h2 : sigma (7 ^ e) ∣ sigma (3 ^ a) * (sigma (7 ^ e) * sigma (l ^ f)) :=
      dvd_mul_of_dvd_right h1 _
    have h3 : sigma (7 ^ e) ∣ 4 * (sigma (3 ^ a) * (sigma (7 ^ e) * sigma (l ^ f))) :=
      dvd_mul_of_dvd_right h2 _
    rw [heq] at h3
    convert h3 using 1
    ring
  have hloc : sigma (7 ^ e) ∣ 7 * 3 ^ a * l ^ f + r * 7 :=
    sigma_prime_pow_dvd_linear hp7 rfl hdvd1
  have h7form : 7 * 3 ^ a * l ^ f + r * 7 = 7 * (3 ^ a * l ^ f + r) := by ring
  rw [h7form] at hloc
  have hnot7 : ¬ (7 ∣ sigma (7 ^ e)) := by
    intro h7dvd
    have hgeom := prime_pow_sigma_mul hp7 e
    have h7Z1 : ((7 : ℕ) : ℤ) ∣ (sigma (7 ^ e) : ℤ) := by exact_mod_cast h7dvd
    have h7Z2 : ((7 : ℕ) : ℤ) ∣ ((7 : ℕ) : ℤ) ^ (e + 1) - 1 := by
      rw [← hgeom]
      exact dvd_mul_of_dvd_right h7Z1 _
    have h7pow : ((7 : ℕ) : ℤ) ∣ ((7 : ℕ) : ℤ) ^ (e + 1) :=
      dvd_pow_self ((7 : ℕ) : ℤ) (by omega)
    have h71 : ((7 : ℕ) : ℤ) ∣ 1 := by
      convert Int.dvd_sub h7pow h7Z2 using 1
      ring
    have h71N : 7 ∣ 1 := by exact_mod_cast h71
    norm_num at h71N
  have hcop7 : Nat.Coprime (sigma (7 ^ e)) 7 :=
    ((Nat.Prime.coprime_iff_not_dvd hp7).mpr hnot7).symm
  exact hcop7.dvd_of_dvd_mul_left hloc

/-- **(7,4) PrimDiv corollary.** For prime `ℓ ∣ e+1`, `Φ_ℓ(7) ∣ 3^a*l^f + r`,
hence `Φ_ℓ(7) <= 3^a*l^f + r`. -/
theorem w805_phi7_dvd {a l e f r ℓ : ℕ} (hl : l.Prime) (h7l : l ≠ 7) (hl3 : l ≠ 3)
    (hℓ : 1 ≤ ℓ) (hdvd : ℓ ∣ e + 1)
    (h : QuasiMiss (3 ^ a * (7 ^ e * l ^ f)) r 4) :
    Phi 7 ℓ ∣ 3 ^ a * l ^ f + r ∧ Phi 7 ℓ ≤ 3 ^ a * l ^ f + r := by
  have hp7 : Nat.Prime 7 := by decide
  have hdvd1 : Phi 7 ℓ ∣ 3 ^ a * l ^ f + r :=
    dvd_trans (phi_dvd_sigma hp7 hdvd) (w805_sigma7_dvd hl h7l hl3 h)
  refine ⟨hdvd1, Nat.le_of_dvd (by have h1 : 0 < 3 ^ a * l ^ f := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hl.pos _); omega) hdvd1⟩

/-- **(7,4) primitive prime divides `3^a*l^f + r`.** For odd prime `ℓ ∣ e+1`
there is a prime `s ≡ 1 [MOD ℓ]` with `s ∣ σ(7^e)` and `s ∣ 3^a*l^f + r`. -/
theorem w805_prim7_dvd {a l e f r ℓ : ℕ} (hl : l.Prime) (h7l : l ≠ 7) (hl3 : l ≠ 3)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdvd : ℓ ∣ e + 1)
    (h : QuasiMiss (3 ^ a * (7 ^ e * l ^ f)) r 4) :
    ∃ s : ℕ, s.Prime ∧ s ∣ sigma (7 ^ e) ∧ s ≡ 1 [MOD ℓ] ∧ s ∣ 3 ^ a * l ^ f + r := by
  have hp7 : Nat.Prime 7 := by decide
  obtain ⟨s, hs, hsdvd, hsmod⟩ := exists_prime_modEq_one_dvd_sigma_of_odd hp7 hℓ hℓ2 hdvd
  exact ⟨s, hs, hsdvd, hsmod, dvd_trans hsdvd (w805_sigma7_dvd hl h7l hl3 h)⟩

end Erdos470
