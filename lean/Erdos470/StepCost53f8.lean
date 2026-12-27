import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaB_13_29)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualB_f8` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualB_f8 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,11,17} : Finset ℕ), 5), (({3,11,19} : Finset ℕ), 5), (({3,17,19} : Finset ℕ), 5), (({3,11,17} : Finset ℕ), 7), (({3,11,17,23} : Finset ℕ), 7), (({3,11,19,23} : Finset ℕ), 7), (({3,17,19,23} : Finset ℕ), 7), (({3,11,17,19,23} : Finset ℕ), 13), (({3,11,17,19,23} : Finset ℕ), 29)]) →
      (75 : ℤ) ≤ slack (M * q) D


set_option maxHeartbeats 6400000 in
theorem w18_windowQ_betaB_13_29 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,11,17} : Finset ℕ), 5), (({3,11,19} : Finset ℕ), 5), (({3,17,19} : Finset ℕ), 5), (({3,11,17} : Finset ℕ), 7), (({3,11,17,23} : Finset ℕ), 7), (({3,11,19,23} : Finset ℕ), 7), (({3,17,19,23} : Finset ℕ), 7), (({3,11,17,19,23} : Finset ℕ), 13), (({3,11,17,19,23} : Finset ℕ), 29)]) → (75 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    q ∈ ([13,29] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
    2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D → (75 : ℤ) ≤ slack (M * q) D := by
  intro M q hadm hpmax hβ hqmem D hD hgt hres hge hle hqD
  have hadm0 := hadm
  obtain ⟨hq, hqn, hqodd, hM0, hModd, -, -, -⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  obtain ⟨D', hDeq⟩ := hqD
  obtain ⟨hDdvd, -⟩ := Nat.mem_properDivisors.mp hD
  have hD'M : D' ∣ M := by
    obtain ⟨k, hk⟩ := hDdvd
    refine ⟨k, Nat.mul_left_cancel hq.pos ?_⟩
    rw [mul_comm q M, hk, hDeq]
    ring
  have hD'0 : D' ≠ 0 := by
    intro h0
    rw [h0] at hDeq
    simp at hDeq
    omega
  have hqnD' : ¬q ∣ D' := fun h => hqn (dvd_trans h hD'M)
  have hσD : sigma D = (q + 1) * sigma D' := by
    rw [hDeq, sigma_mul_of_coprime ((hq.coprime_iff_not_dvd).mpr hqnD'), sigma_prime q hq]
  have hE0 : 0 ≤ ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) := by
    have h1 : ((2 * D : ℕ) : ℚ) ≤ (sigma D : ℚ) := by exact_mod_cast hge
    rw [hσD, hDeq] at h1
    push_cast at h1
    linarith [h1]
  have hE52 : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ 50 := by
    have h1 : (sigma D : ℚ) ≤ ((2 * D + 50 : ℕ) : ℚ) := by exact_mod_cast hle
    rw [hσD, hDeq] at h1
    push_cast at h1
    linarith [h1]
  have hbig : 100000000 < q * D' := by rw [← hDeq]; exact hgt
  have hsuppSub : ∀ p ∈ D'.primeFactors, p ∈ ({3,11,17,19,23} : Finset ℕ) := by
    intro p hp
    have h2 := Nat.primeFactors_mono hD'M hMne hp
    rwa [w12_primeFactors_betaB hMne hModd hpmax hβ] at h2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqmem
  rcases hqmem with rfl|rfl
  · -- q = 13
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (13 : ℚ) / ((13 : ℚ) + 1)
    · exact False.elim (w18_window_false_of_thr hq hD'0 hthr hE0)
    · by_cases h3 : 3 ∣ D' <;> by_cases h11 : 11 ∣ D' <;> by_cases h17 : 17 ∣ D' <;> by_cases h19 : 19 ∣ D' <;> by_cases h23 : 23 ∣ D'
      · have hsupp : D'.primeFactors = ({3,11,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 13 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = (∅ : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · intro h
            exact (Finset.notMem_empty p h).elim
        rw [hsupp] at hthr
        simp only [Finset.prod_empty] at hthr
        norm_num at hthr
  · -- q = 29
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (29 : ℚ) / ((29 : ℚ) + 1)
    · exact False.elim (w18_window_false_of_thr hq hD'0 hthr hE0)
    · by_cases h3 : 3 ∣ D' <;> by_cases h11 : 11 ∣ D' <;> by_cases h17 : 17 ∣ D' <;> by_cases h19 : 19 ∣ D' <;> by_cases h23 : 23 ∣ D'
      · have hsupp : D'.primeFactors = ({3,11,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 29 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = (∅ : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · intro h
            exact (Finset.notMem_empty p h).elim
        rw [hsupp] at hthr
        simp only [Finset.prod_empty] at hthr
        norm_num at hthr

end Erdos470