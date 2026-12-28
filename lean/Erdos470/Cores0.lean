import Erdos470.CheckerPrimeFull
import Erdos470.StepCost53h0
import Mathlib.Tactic

namespace Erdos470


/-!
# Wave19_03 helpers: tuple facts for Checker′ cores

Tuple β/pmax/odd/support/sentinel facts for `McA = 3·7^a·11^b·13^c·17^d`
(βa ranges) and `McB = 3^a·11^b·17^c·19^d·23^e` (βb ranges), in the exact
shapes consumed by `w12_I_le_betaA/B` (FitExcAlt:178/:210) and the generic
family/excess lemmas (`StepCost53h0`). No admissibility is assumed.
-/


open Finset

theorem w19_mem_range'_ge {s n a : ℕ} (h : a ∈ List.range' s n) : s ≤ a := by
  obtain ⟨i, _, hi⟩ := List.mem_range'.mp h
  omega

theorem w19_mem_range'_lt {s n a : ℕ} (h : a ∈ List.range' s n) : a < s + n := by
  obtain ⟨i, hi2, hi⟩ := List.mem_range'.mp h
  omega

/-- Factorization of the βa tuple at every prime index. -/
theorem w19_fact_tupleA (a b c d p : ℕ) :
    (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization p =
      (if p = 3 then 1 else 0) + (if p = 7 then a else 0) +
        (if p = 11 then b else 0) + (if p = 13 then c else 0) +
        (if p = 17 then d else 0) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  simp only [Nat.factorization_mul (by positivity : (3 * 7 ^ a * 11 ^ b * 13 ^ c : ℕ) ≠ 0) (by positivity : (17 ^ d : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (3 * 7 ^ a * 11 ^ b : ℕ) ≠ 0) (by positivity : (13 ^ c : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (3 * 7 ^ a : ℕ) ≠ 0) (by positivity : (11 ^ b : ℕ) ≠ 0),
    Nat.factorization_mul (by norm_num : (3:ℕ) ≠ 0) (by positivity : (7 ^ a : ℕ) ≠ 0),
    Nat.factorization_pow, h3.factorization, h7.factorization, h11.factorization,
    h13.factorization, h17.factorization, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply]
  simp only [smul_eq_mul]
  by_cases hp3 : p = 3 <;> by_cases hp7 : p = 7 <;> by_cases hp11 : p = 11 <;>
    by_cases hp13 : p = 13 <;> by_cases hp17 : p = 17 <;> simp_all <;> omega

/-- Factorization of the βb tuple at every prime index. -/
theorem w19_fact_tupleB (a b c d e p : ℕ) :
    (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization p =
      (if p = 3 then a else 0) + (if p = 11 then b else 0) +
        (if p = 17 then c else 0) + (if p = 19 then d else 0) +
        (if p = 23 then e else 0) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  simp only [Nat.factorization_mul (by positivity : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d : ℕ) ≠ 0) (by positivity : (23 ^ e : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (3 ^ a * 11 ^ b * 17 ^ c : ℕ) ≠ 0) (by positivity : (19 ^ d : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (3 ^ a * 11 ^ b : ℕ) ≠ 0) (by positivity : (17 ^ c : ℕ) ≠ 0),
    Nat.factorization_mul (by positivity : (3 ^ a : ℕ) ≠ 0) (by positivity : (11 ^ b : ℕ) ≠ 0),
    Nat.factorization_pow, h3.factorization, h11.factorization,
    h17.factorization, h19.factorization, h23.factorization, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply]
  simp only [smul_eq_mul]
  by_cases hp3 : p = 3 <;> by_cases hp11 : p = 11 <;> by_cases hp17 : p = 17 <;>
    by_cases hp19 : p = 19 <;> by_cases hp23 : p = 23 <;> simp_all <;> omega

theorem w19_supp_tupleA {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).primeFactors =
      ({3, 7, 11, 13, 17} : Finset ℕ) := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, w19_fact_tupleA]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hp3 : p = 3 <;> by_cases hp7 : p = 7 <;> by_cases hp11 : p = 11 <;>
    by_cases hp13 : p = 13 <;> by_cases hp17 : p = 17 <;> simp_all <;> omega

theorem w19_supp_tupleB {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).primeFactors =
      ({3, 11, 17, 19, 23} : Finset ℕ) := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, w19_fact_tupleB]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hp3 : p = 3 <;> by_cases hp11 : p = 11 <;> by_cases hp17 : p = 17 <;>
    by_cases hp19 : p = 19 <;> by_cases hp23 : p = 23 <;> simp_all <;> omega

theorem w19_betaA_tuple {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    w8BetaA (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [w19_fact_tupleA] <;> simp <;> omega

theorem w19_betaB_tuple {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    w8BetaB (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [w19_fact_tupleB] <;> simp <;> omega

theorem w19_pmax_tupleA {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    w606PmaxLE23 (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
  intro p hp hpdvd
  have hne : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) ≠ 0 := by positivity
  have hmem : p ∈ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hne⟩
  rw [w19_supp_tupleA ha hb hc hd] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem w19_pmax_tupleB {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    w606PmaxLE23 (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
  intro p hp hpdvd
  have hne : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) ≠ 0 := by positivity
  have hmem : p ∈ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hne⟩
  rw [w19_supp_tupleB ha hb hc hd he] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem w19_odd_tupleA (a b c d : ℕ) : Odd (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
  apply Odd.mul
  · apply Odd.mul
    · apply Odd.mul
      · apply Odd.mul
        · norm_num
        · apply Odd.pow; norm_num
      · apply Odd.pow; norm_num
    · apply Odd.pow; norm_num
  · apply Odd.pow; norm_num

theorem w19_odd_tupleB (a b c d e : ℕ) : Odd (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
  apply Odd.mul
  · apply Odd.mul
    · apply Odd.mul
      · apply Odd.mul
        · apply Odd.pow; norm_num
        · apply Odd.pow; norm_num
      · apply Odd.pow; norm_num
    · apply Odd.pow; norm_num
  · apply Odd.pow; norm_num

/-- Sentinel at the βa tuple (no admissibility: `w12_I_le_betaA` needs only
`≠0`, odd, pmax, β). -/
theorem w19_sentinelA_tuple {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    I (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) ≤ 17017 / 8640 :=
  w12_I_le_betaA (by positivity) (w19_odd_tupleA a b c d)
    (w19_pmax_tupleA ha hb hc hd) (w19_betaA_tuple ha hb hc hd)

/-- Sentinel at the βb tuple. -/
theorem w19_sentinelB_tuple {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    I (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) ≤ 7429 / 3840 :=
  w12_I_le_betaB (by positivity) (w19_odd_tupleB a b c d e)
    (w19_pmax_tupleB ha hb hc hd he) (w19_betaB_tuple ha hb hc hd he)

/-- Generic Δ=1 `q∤D` vacuity by sentinel: `D∣M·q`, `q∤D` ⟹ `D∣M`, and
`σ(D)+1=2D` forces `I(D)=2−1/D >` sentinel. -/
theorem w19_delta1_false_of_sentinel {M q D : ℕ} (hq : q.Prime) (hM0 : M ≠ 0)
    (hsent : I M ≤ 17017 / 8640) (hDdvd : D ∣ M * q) (h276 : 276 < D)
    (hσ : sigma D + 1 = 2 * D) (hqD : ¬ q ∣ D) : False := by
  have hD0 : 0 < D := by omega
  have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ M := hcop.dvd_of_dvd_mul_right hDdvd
  have hID : I D ≤ 17017 / 8640 := le_trans (w17_I_le_of_dvd hM0 (by omega) hDM) hsent
  have hσQ : (D : ℚ) * I D = 2 * (D : ℚ) - 1 := by
    have h1 := w20_sigma_eq hD0
    have h2 : (sigma D : ℚ) = 2 * (D : ℚ) - 1 := by
      have h3 : ((sigma D + 1 : ℕ) : ℚ) = ((2 * D : ℕ) : ℚ) := by exact_mod_cast hσ
      push_cast at h3
      linarith [h3]
    rw [h2] at h1
    exact h1.symm
  have hle := mul_le_mul_of_nonneg_left hID (show (0 : ℚ) ≤ (D : ℚ) by exact_mod_cast hD0.le)
  have hD277 : (276 : ℚ) < (D : ℚ) := by exact_mod_cast h276
  linarith [hσQ, hle, hD277]

/-- βb analogue (sentinel `7429/3840`). -/
theorem w19_delta1_false_of_sentinelB {M q D : ℕ} (hq : q.Prime) (hM0 : M ≠ 0)
    (hsent : I M ≤ 7429 / 3840) (hDdvd : D ∣ M * q) (h276 : 276 < D)
    (hσ : sigma D + 1 = 2 * D) (hqD : ¬ q ∣ D) : False := by
  have hD0 : 0 < D := by omega
  have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ M := hcop.dvd_of_dvd_mul_right hDdvd
  have hID : I D ≤ 7429 / 3840 := le_trans (w17_I_le_of_dvd hM0 (by omega) hDM) hsent
  have hσQ : (D : ℚ) * I D = 2 * (D : ℚ) - 1 := by
    have h1 := w20_sigma_eq hD0
    have h2 : (sigma D : ℚ) = 2 * (D : ℚ) - 1 := by
      have h3 : ((sigma D + 1 : ℕ) : ℚ) = ((2 * D : ℕ) : ℚ) := by exact_mod_cast hσ
      push_cast at h3
      linarith [h3]
    rw [h2] at h1
    exact h1.symm
  have hle := mul_le_mul_of_nonneg_left hID (show (0 : ℚ) ≤ (D : ℚ) by exact_mod_cast hD0.le)
  have hD277 : (276 : ℚ) < (D : ℚ) := by exact_mod_cast h276
  linarith [hσQ, hle, hD277]

/-- **Δ1 tuple core βa** (= `w18Delta1TuplePrimeA` of CheckerPrimeFull §11,
hence `w18MidTupleDelta1A'_f` by `w18Delta1TupleA'_of_tuple`). -/
theorem w19Delta1TuplePrimeA_proved : w18Delta1TuplePrimeA := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 _hle1e8 _hDlt _hres hσ1 hqD
  exact w19_delta1_false_of_sentinel (w18_prime_of_mem_QsA_f hqmem) (by positivity)
    (w19_sentinelA_tuple (w19_mem_range'_ge ha) (w19_mem_range'_ge hb)
      (w19_mem_range'_ge hc) (w19_mem_range'_ge hdd))
    hDdvd h276 hσ1 hqD

/-- **Δ1 tuple core βb** (= `w18Delta1TuplePrimeB`). -/
theorem w19Delta1TuplePrimeB_proved : w18Delta1TuplePrimeB := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 _hle1e8 _hDlt _hres hσ1 hqD
  exact w19_delta1_false_of_sentinelB (w18_prime_of_mem_QsB_f hqmem) (by positivity)
    (w19_sentinelB_tuple (w19_mem_range'_ge ha) (w19_mem_range'_ge hb)
      (w19_mem_range'_ge hc) (w19_mem_range'_ge hdd) (w19_mem_range'_ge he))
    hDdvd h276 hσ1 hqD

end Erdos470
