import Erdos470.StepCost53c
import Erdos470.FitExcAlt
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 5) rest components: Δ=1 q∤D vacuity, cores for StepData/exact-sum

* Δ=1: for `q ∤ D`, `σ(D) < 2D−1` from `I(D) ≤ I(M) ≤ Ihi(β) < 2 − 1/D`
  (D>10^8), contradicting `σ(D)+1=2D`. Hence the exclusion reduces to
  `w18Delta1QD` (`q∣D` case; square form from integrated parity).
* StepData: `w18StepCore` (consecutive-step form: log-sum telescopes to `log D`)
  ⟹ `w16StepDataExistence` (assembly proved; core existence remains).
* Exact-sum small-σ: `w18ExactSumCore` (abstract Ψgrowth core) ⟹
  `w17ExactSumLiftSmallSigma` (assembly proved; core remains).
* Mid frontier: certificate Prop `w18MidFrontier` stated (design only;
  `w17_Psi_frontier` integrated); evaluation not run.
Headline `w18_w8FitExc_of_rest` modulo exactly: `w17DeltaWindowQ` (window chunks,
separate files), `w18ExactSumCore`, `w16MidCheckerA`, `w16MidCheckerB`,
`w18StepCore`, `w18Delta1QD`.
-/

namespace Erdos470

open Finset

/-! ## Δ=1 vacuity for `q ∤ D` -/

/-- Generic Δ=1 exclusion outside `q∣D`, from an `I(M) ≤ B < 2 − 10⁻⁸` bound. -/
theorem w18_delta1_false_of_not_dvd {M q D : ℕ} {B : ℚ}
    (hadm : w606Adm M q) (hpmax : w606PmaxLE23 M)
    (hIhi : I M ≤ B) (hB : B < 2 - 1 / 100000000)
    (hDdvd : D ∣ M) (hDgt : 100000000 < D) (hΔ : sigma D + 1 = 2 * D) : False := by
  obtain ⟨hq, hqn, -, hM0, hModd, -, -, -⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hD0 : 0 < D := by omega
  have hIle : I D ≤ I M := w17_I_le_of_dvd hMne (by omega) hDdvd
  have hσeq : (sigma D : ℚ) = (D : ℚ) * I D := by
    unfold I
    field_simp
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD0
  have hDcast : (100000000 : ℚ) ≤ (D : ℚ) := by exact_mod_cast (le_of_lt hDgt)
  have hBD : B * (D : ℚ) < 2 * (D : ℚ) - 1 := by
    have h1 : B * (D : ℚ) < (2 - 1 / 100000000) * (D : ℚ) :=
      mul_lt_mul_of_pos_right hB hDpos
    have h2 : (1 : ℚ) ≤ (1 / 100000000) * (D : ℚ) := by
      have h3 := mul_le_mul_of_nonneg_left hDcast (show (0 : ℚ) ≤ 1 / 100000000 by norm_num)
      have h4 : (1 / 100000000 : ℚ) * 100000000 = 1 := by norm_num
      linarith [h3, h4]
    linarith [h1, h2]
  have hσlt : (sigma D : ℚ) < 2 * (D : ℚ) - 1 := by
    rw [hσeq]
    calc (D : ℚ) * I D ≤ B * (D : ℚ) := by
          rw [mul_comm (D : ℚ) (I D)]
          exact mul_le_mul_of_nonneg_right (le_trans hIle hIhi) hDpos.le
      _ < 2 * (D : ℚ) - 1 := hBD
  have hΔQ : (sigma D : ℚ) + 1 = 2 * (D : ℚ) := by exact_mod_cast hΔ
  linarith [hσlt, hΔQ]

/-- Remaining Δ=1 exclusion: only `q ∣ D` (square form). -/
def w18Delta1QD : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 1 = 2 * D → (∀ p : ℕ, Even (D.factorization p)) → q ∣ D → False) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 1 = 2 * D → (∀ p : ℕ, Even (D.factorization p)) → q ∣ D → False)

/-- Full Δ=1 square exclusion from `w18Delta1QD` + `q∤D` vacuity. -/
theorem w16Delta1SquareExclusion_of_q (hq : w18Delta1QD) : w16Delta1SquareExclusion := by
  constructor
  · intro M q hadm hpmax hβ D hD hgt hres hσ1 hsq
    by_cases hqD : q ∣ D
    · exact hq.1 M q hadm hpmax hβ D hD hgt hres hσ1 hsq hqD
    · have hDM : D ∣ M := by
        obtain ⟨hq', hqn, -, -, -, -, -, -⟩ := hadm
        have hcop : Nat.Coprime D q :=
          ((Nat.Prime.coprime_iff_not_dvd hq').mpr hqD).symm
        exact hcop.dvd_of_dvd_mul_right (Nat.mem_properDivisors.mp hD).1
      have hMne : M ≠ 0 := by
        obtain ⟨-, -, -, hM0, -, -, -, -⟩ := hadm
        omega
      have hIhi : I M ≤ 17017 / 8640 := by
        obtain ⟨-, -, -, -, hModd, -, -, -⟩ := hadm
        exact w12_I_le_betaA hMne hModd hpmax hβ
      exact w18_delta1_false_of_not_dvd hadm hpmax hIhi (by norm_num) hDM hgt hσ1
  · intro M q hadm hpmax hβ D hD hgt hres hσ1 hsq
    by_cases hqD : q ∣ D
    · exact hq.2 M q hadm hpmax hβ D hD hgt hres hσ1 hsq hqD
    · have hDM : D ∣ M := by
        obtain ⟨hq', hqn, -, -, -, -, -, -⟩ := hadm
        have hcop : Nat.Coprime D q :=
          ((Nat.Prime.coprime_iff_not_dvd hq').mpr hqD).symm
        exact hcop.dvd_of_dvd_mul_right (Nat.mem_properDivisors.mp hD).1
      have hMne : M ≠ 0 := by
        obtain ⟨-, -, -, hM0, -, -, -, -⟩ := hadm
        omega
      have hIhi : I M ≤ 7429 / 3840 := by
        obtain ⟨-, -, -, -, hModd, -, -, -⟩ := hadm
        exact w12_I_le_betaB hMne hModd hpmax hβ
      exact w18_delta1_false_of_not_dvd hadm hpmax hIhi (by norm_num) hDM hgt hσ1

/-! ## Exact-sum core (small σ) -/

/-- Abstract exact-sum growth core: for `¬p∣A`, `d∣A`, `d<12p`, the exact sum
**⚠ AUDIT 2026-12-27: FALSE AS STATED (trivial counterexample A=d=1,p=3,i=2: sum 13<71). Needs shape-restricted restatement (beta-shapes, D>276) before discharge — wave19_rebuttal_01. All StepCost53 headlines through it are vacuous until restated.**
over scales reaches `2dp^i+53` (threshold form as hypothesis Prop). -/
def w18ExactSumCore : Prop :=
  ∀ (A d p i : ℕ), p.Prime → ¬ p ∣ A → d ∣ A → 0 < d → d < 12 * p →
    sigma (d * p ^ i) < 2 * (d * p ^ i) + 53 →
    2 * (d * p ^ i) + 53 ≤ ∑ t ∈ Finset.range (i + 1),
      p ^ (i - t) * Psi A (d * p ^ t + 1)

/-- `w17ExactSumLiftSmallSigma` from `w18ExactSumCore` (βa; βb via the same core
with threshold 51 ⊂ 53 — the core at 53 implies the 51 form since the sum is
the same and `2D+51 ≤ 2D+53`). -/
theorem w17ExactSumLiftSmallSigma_of_core (hcore : w18ExactSumCore) :
    w17ExactSumLiftSmallSigma := by
  constructor
  · intro M q hadm hpmax hβ D hD h47 h276 hlift hσlt
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hMq0 : M * q ≠ 0 := by
      obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
      exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
    have hD0 : D ≠ 0 := by omega
    have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
    obtain ⟨hA0, hpA, hNeq, hDeq, -⟩ := w15_decomp_eq hMq0 hD0 hp hDdvd
    obtain ⟨-, hpd, -, -, -⟩ := w15_decomp_eq hD0 hD0 hp (dvd_refl D)
    have hdA : w8Cofactor D p ∣ w8Cofactor (M * q) p := by
      have hcop1 : Nat.Coprime (w8Cofactor D p) p :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
      have hcopa : Nat.Coprime (w8Cofactor D p) (p ^ (M * q).factorization p) :=
        (Nat.coprime_pow_right_iff (hp.factorization_pos_of_dvd hMq0
          (dvd_trans hpD hDdvd)) _ _).mpr hcop1
      apply hcopa.dvd_of_dvd_mul_right
      rw [← hNeq]
      refine dvd_trans ?_ hDdvd
      exact ⟨p ^ D.factorization p, hDeq⟩
    have hdpos : 0 < w8Cofactor D p := by
      by_contra h0
      have hz : w8Cofactor D p = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz] at hDeq
      simp at hDeq
      exact hD0 hDeq
    have hσcore : sigma (w8Cofactor D p * p ^ D.factorization p) <
        2 * (w8Cofactor D p * p ^ D.factorization p) + 53 := by
      rw [← hDeq]
      exact hσlt
    have hc := hcore (w8Cofactor (M * q) p) (w8Cofactor D p) p (D.factorization p)
      hp hpA hdA hdpos hdlt hσcore
    rw [← hDeq] at hc
    exact ⟨p, hp, hpD, hdlt, hc⟩
  · intro M q hadm hpmax hβ D hD h47 h276 hlift hσlt
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hMq0 : M * q ≠ 0 := by
      obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
      exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
    have hD0 : D ≠ 0 := by omega
    have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
    obtain ⟨hA0, hpA, hNeq, hDeq, -⟩ := w15_decomp_eq hMq0 hD0 hp hDdvd
    obtain ⟨-, hpd, -, -, -⟩ := w15_decomp_eq hD0 hD0 hp (dvd_refl D)
    have hdA : w8Cofactor D p ∣ w8Cofactor (M * q) p := by
      have hcop1 : Nat.Coprime (w8Cofactor D p) p :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
      have hcopa : Nat.Coprime (w8Cofactor D p) (p ^ (M * q).factorization p) :=
        (Nat.coprime_pow_right_iff (hp.factorization_pos_of_dvd hMq0
          (dvd_trans hpD hDdvd)) _ _).mpr hcop1
      apply hcopa.dvd_of_dvd_mul_right
      rw [← hNeq]
      refine dvd_trans ?_ hDdvd
      exact ⟨p ^ D.factorization p, hDeq⟩
    have hdpos : 0 < w8Cofactor D p := by
      by_contra h0
      have hz : w8Cofactor D p = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz] at hDeq
      simp at hDeq
      exact hD0 hDeq
    have hσcore : sigma (w8Cofactor D p * p ^ D.factorization p) <
        2 * (w8Cofactor D p * p ^ D.factorization p) + 53 := by
      rw [← hDeq]
      omega
    have hc := hcore (w8Cofactor (M * q) p) (w8Cofactor D p) p (D.factorization p)
      hp hpA hdA hdpos hdlt hσcore
    rw [← hDeq] at hc
    exact ⟨p, hp, hpD, hdlt, by omega⟩

/-! ## StepData core (consecutive-step form) -/

/-- Consecutive-step core: divisor steps with `μ ≥ 41/20` and telescoping
log-sum `= log D`. This is the remaining Lemma-4 core (per-step inequality). -/
def w18StepCore : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D →
      ∃ (T : Finset ℕ) (x c : ℕ → ℝ),
        (∀ i ∈ T, -1 < x i) ∧ (∀ i ∈ T, 0 ≤ c i) ∧
        (∀ i ∈ T, (41 / 20) * (D : ℝ) * x i ≤ c i) ∧
        (∑ i ∈ T, Real.log (1 + x i)) = Real.log (D : ℝ) ∧
        (∑ i ∈ T, c i) ≤ (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) ∧
        (∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D →
      ∃ (T : Finset ℕ) (x c : ℕ → ℝ),
        (∀ i ∈ T, -1 < x i) ∧ (∀ i ∈ T, 0 ≤ c i) ∧
        (∀ i ∈ T, (41 / 20) * (D : ℝ) * x i ≤ c i) ∧
        (∑ i ∈ T, Real.log (1 + x i)) = Real.log (D : ℝ) ∧
        (∑ i ∈ T, c i) ≤ (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) ∧
        (∃ i ∈ T, (2 / 3 : ℝ) ≤ x i * c i))

/-- `w16StepDataExistence` from `w18StepCore`: telescoped log-sum dominates
`log(2/I(D)) − log(1+1/D)` since `I(D) ≥ 1` and `D ≥ 2`. -/
theorem w16StepDataExistence_of_core (hcore : w18StepCore) : w16StepDataExistence := by
  have hlogdom : ∀ D : ℕ, 0 < D → 2 ≤ D →
      Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)) ≤ Real.log (D : ℝ) := by
    intro D hD0 hD2
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hσge : D ≤ sigma D := by
      unfold sigma
      exact Finset.single_le_sum (fun e _ => Nat.zero_le e)
        (Nat.mem_divisors.mpr ⟨dvd_refl D, Nat.ne_of_gt hD0⟩)
    have hIeq : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I; push_cast; ring
    have hIposR : (0 : ℝ) < ((I D : ℚ) : ℝ) := by
      rw [hIeq]
      exact div_pos (by exact_mod_cast (lt_of_lt_of_le hD0 hσge)) hDpos
    have hIge1 : (1 : ℝ) ≤ ((I D : ℚ) : ℝ) := by
      rw [hIeq]
      exact (le_div_iff₀ hDpos).mpr (by rw [one_mul]; exact_mod_cast hσge)
    have hlog2I : Real.log (2 / ((I D : ℚ) : ℝ)) ≤ Real.log 2 := by
      apply Real.log_le_log (div_pos (by norm_num) hIposR)
      rw [div_le_iff₀ (by linarith [hIge1] : (0 : ℝ) < ((I D : ℚ) : ℝ))]
      linarith [hIge1]
    have hlogpos : (0 : ℝ) ≤ Real.log (1 + 1 / (D : ℝ)) := by
      have h1 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      exact Real.log_nonneg (by linarith)
    have hlogD2 : Real.log 2 ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hD2)
    linarith [hlog2I, hlogpos, hlogD2]
  constructor
  · intro M q hadm hpmax hβ D hD hgt hres hσ2
    obtain ⟨T, x, c, hx1, hcnn, hmu, hlogsum, hsumc, hstep⟩ :=
      hcore.1 M q hadm hpmax hβ D hD hgt hres hσ2
    exact Or.inl ⟨T, x, c, hx1, hcnn, hmu, by rw [hlogsum]; exact hlogdom D (by omega) (by omega),
      hsumc, hstep⟩
  · intro M q hadm hpmax hβ D hD hgt hres hσ2
    obtain ⟨T, x, c, hx1, hcnn, hmu, hlogsum, hsumc, hstep⟩ :=
      hcore.2 M q hadm hpmax hβ D hD hgt hres hσ2
    exact Or.inl ⟨T, x, c, hx1, hcnn, hmu, by rw [hlogsum]; exact hlogdom D (by omega) (by omega),
      hsumc, hstep⟩

/-! ## Mid frontier (certificate format) -/

/-- Frontier checker form: tuples capped at `log_p D` (per-`D` frontier).
`w17_Psi_frontier` (integrated) gives `Ψ'_Mc(D) = Ψ'` of the `D`-capped tuple;
evaluation not run (directive). -/
def w18MidFrontier : Prop :=
  (∀ a b c d q D : ℕ, a ∈ List.range' 1 (Nat.log 7 D) →
    b ∈ List.range' 1 (Nat.log 11 D) → c ∈ List.range' 1 (Nat.log 13 D) →
    d ∈ List.range' 1 (Nat.log 17 D) → q ∈ w12QsA →
    D ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) * q → 276 < D → D ≤ 100000000 →
    w8ResidualCase D →
    2 * D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (D + 1) +
      q * Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (D / q + 1)) ∧
  (∀ a b c d e q D : ℕ, a ∈ List.range' 3 (Nat.log 3 D - 2) →
    b ∈ List.range' 1 (Nat.log 11 D) → c ∈ List.range' 1 (Nat.log 17 D) →
    d ∈ List.range' 1 (Nat.log 19 D) → e ∈ List.range' 1 (Nat.log 23 D) →
    q ∈ w12QsB →
    D ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) * q → 276 < D → D ≤ 100000000 →
    w8ResidualCase D →
    2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (D + 1) +
      q * Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (D / q + 1))

/-- Updated headline: modulo `w17DeltaWindowQ` (window chunks), `w18ExactSumCore`,
`w16MidCheckerA/B`, `w18StepCore`, `w18Delta1QD`. -/
theorem w18_w8FitExc_of_rest (hliftcore : w18ExactSumCore)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hstepcore : w18StepCore) (hdelta1q : w18Delta1QD)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w17_w8FitExc_of_components (w17ExactSumLiftSmallSigma_of_core hliftcore)
    hmidA hmidB (w16StepDataExistence_of_core hstepcore)
    (w16Delta1SquareExclusion_of_q hdelta1q) hwindowQ

/-! ## Two-step StepData construction (sharper core: `w18StepGap`) -/

/-- Gap core: `Ψ'_N(D) − σ(D)` dominates `(41/20)·Δ_G + √(41D/30)`. -/
def w18StepGap : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30)
        ≤ (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30)
        ≤ (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ))

/-- Two-step StepData from the gap core: main step `x₀` matching the log-sum
exactly, auxiliary step `x₁ = √((2/3)/((41/20)D))` providing `x₁c₁ = 2/3`. -/
theorem w18_stepdata_of_gap {N D : ℕ} (hN : N ≠ 0) (hD0 : 0 < D) (hDN : D ∣ N)
    (hDgt : 100000000 < D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hgap : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30)
      ≤ (Psi N (D + 1) : ℝ) - (sigma D : ℝ)) :
    w16StepData N D := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hσge : D ≤ sigma D := by
    unfold sigma
    exact Finset.single_le_sum (fun e _ => Nat.zero_le e)
      (Nat.mem_divisors.mpr ⟨dvd_refl D, Nat.ne_of_gt hD0⟩)
  have hIeq : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
    unfold I; push_cast; ring
  have hσpos : (0 : ℝ) < (sigma D : ℝ) := by exact_mod_cast (lt_of_lt_of_le hD0 hσge)
  have hIposR : (0 : ℝ) < ((I D : ℚ) : ℝ) := by
    rw [hIeq]; exact div_pos hσpos hDpos
  have hIge1 : (1 : ℝ) ≤ ((I D : ℚ) : ℝ) := by
    rw [hIeq]
    exact (le_div_iff₀ hDpos).mpr (by rw [one_mul]; exact_mod_cast hσge)
  have hΔnn : (0 : ℝ) ≤ 2 * (D : ℝ) - (sigma D : ℝ) := by
    have h : ((sigma D + 2 : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast hσ2
    push_cast at h
    linarith
  set x0 : ℝ := (2 / ((I D : ℚ) : ℝ)) / (1 + 1 / (D : ℝ)) - 1 with hx0def
  set x1 : ℝ := Real.sqrt ((2 / 3) / ((41 / 20) * (D : ℝ))) with hx1def
  have hx1nn : 0 ≤ x1 := Real.sqrt_nonneg _
  have hx1pos : 0 < x1 := by
    rw [hx1def]
    exact Real.sqrt_pos.mpr (by positivity)
  have h1x0 : (0 : ℝ) < 1 + x0 := by
    rw [hx0def]
    have h1 : (0 : ℝ) < (2 / ((I D : ℚ) : ℝ)) / (1 + 1 / (D : ℝ)) := by
      apply div_pos (div_pos (by norm_num) hIposR)
      have h2 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    linarith
  have hx0gt : -1 < x0 := by linarith
  have hlogx0 : Real.log (1 + x0) =
      Real.log (2 / ((I D : ℚ) : ℝ)) - Real.log (1 + 1 / (D : ℝ)) := by
    have heq : 1 + x0 = (2 / ((I D : ℚ) : ℝ)) / (1 + 1 / (D : ℝ)) := by
      rw [hx0def]; ring
    rw [heq, Real.log_div (by positivity) (by
      have h2 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      positivity)]
  have hx1sq : x1 * x1 = (2 / 3) / ((41 / 20) * (D : ℝ)) := by
    rw [hx1def]
    exact Real.mul_self_sqrt (by positivity)
  have hc1eq : (41 / 20) * (D : ℝ) * x1 = Real.sqrt (41 * (D : ℝ) / 30) := by
    have hnn : (0 : ℝ) ≤ ((41 / 20) * (D : ℝ)) ^ 2 := by positivity
    calc (41 / 20) * (D : ℝ) * x1
        = Real.sqrt (((41 / 20) * (D : ℝ)) ^ 2) * Real.sqrt ((2 / 3) / ((41 / 20) * (D : ℝ))) := by
          rw [hx1def, Real.sqrt_sq (mul_nonneg (by norm_num) hDpos.le)]
      _ = Real.sqrt (((41 / 20) * (D : ℝ)) ^ 2 * ((2 / 3) / ((41 / 20) * (D : ℝ)))) := by
          rw [Real.sqrt_mul hnn]
      _ = Real.sqrt (41 * (D : ℝ) / 30) := by
          congr 1
          field_simp [hDpos.ne']
          norm_num
  have hx0le : x0 ≤ (2 * (D : ℝ) - (sigma D : ℝ)) / (D : ℝ) := by
    have h2I : 2 / ((I D : ℚ) : ℝ) = 2 * (D : ℝ) / (sigma D : ℝ) := by
      rw [hIeq, div_div_eq_mul_div]
    have hle1 : (2 / ((I D : ℚ) : ℝ)) / (1 + 1 / (D : ℝ)) ≤ 2 / ((I D : ℚ) : ℝ) := by
      apply div_le_self (by positivity)
      have h2 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    have hle2 : (2 * (D : ℝ) - (sigma D : ℝ)) / (sigma D : ℝ) =
        2 * (D : ℝ) / (sigma D : ℝ) - 1 := by field_simp [hσpos.ne']
    have hle3 : (2 * (D : ℝ) - (sigma D : ℝ)) / (sigma D : ℝ) ≤
        (2 * (D : ℝ) - (sigma D : ℝ)) / (D : ℝ) :=
      div_le_div_of_nonneg_left hΔnn hDpos (by exact_mod_cast hσge)
    rw [hx0def]
    linarith [hle1, h2I, hle2, hle3]
  refine Or.inl ⟨{0, 1}, fun i => if i = 0 then x0 else x1,
    fun i => if i = 0 then (if 0 ≤ x0 then (41 / 20) * (D : ℝ) * x0 else 0)
      else (41 / 20) * (D : ℝ) * x1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · show (-1 : ℝ) < x0
      exact hx0gt
    · show (-1 : ℝ) < x1
      linarith [hx1nn]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · show (0 : ℝ) ≤ (if 0 ≤ x0 then (41 / 20) * (D : ℝ) * x0 else 0)
      split_ifs with h
      · have hDnn : (0 : ℝ) ≤ (D : ℝ) := hDpos.le
        positivity
      · exact le_rfl
    · show (0 : ℝ) ≤ (41 / 20) * (D : ℝ) * x1
      positivity
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · show (41 / 20) * (D : ℝ) * x0 ≤
        (if 0 ≤ x0 then (41 / 20) * (D : ℝ) * x0 else 0)
      split_ifs with h
      · exact le_rfl
      · have hx0le0 : x0 ≤ 0 := le_of_not_ge h
        have hnn : (0 : ℝ) ≤ (41 / 20) * (D : ℝ) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hnn hx0le0
    · show (41 / 20) * (D : ℝ) * x1 ≤ (41 / 20) * (D : ℝ) * x1
      exact le_rfl
  · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    have hlogx1 : (0 : ℝ) ≤ Real.log (1 + x1) :=
      Real.log_nonneg (by linarith [hx1nn])
    show Real.log (1 + x0) + Real.log (1 + x1) ≥ _
    rw [hlogx0]
    linarith [hlogx1]
  · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    have hc0le : (if 0 ≤ x0 then (41 / 20) * (D : ℝ) * x0 else 0) ≤
        (41 / 20) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
      split_ifs with h
      · have h1 : (41 / 20) * (D : ℝ) * x0 ≤
            (41 / 20) * (D : ℝ) * ((2 * (D : ℝ) - (sigma D : ℝ)) / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hx0le (by positivity)
        have h2 : (41 / 20) * (D : ℝ) * ((2 * (D : ℝ) - (sigma D : ℝ)) / (D : ℝ)) =
            (41 / 20) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp [hDpos.ne']
        linarith [h1, h2]
      · exact mul_nonneg (by norm_num) hΔnn
    show (if 0 ≤ x0 then (41 / 20) * (D : ℝ) * x0 else 0) +
        (41 / 20) * (D : ℝ) * x1 ≤ _
    rw [hc1eq]
    linarith [hc0le, hgap]
  · refine ⟨1, by simp, ?_⟩
    show (2 / 3 : ℝ) ≤ x1 * ((41 / 20) * (D : ℝ) * x1)
    have heq : x1 * ((41 / 20) * (D : ℝ) * x1) = 2 / 3 := by
      calc x1 * ((41 / 20) * (D : ℝ) * x1)
          = ((41 / 20) * (D : ℝ)) * (x1 * x1) := by ring
        _ = ((41 / 20) * (D : ℝ)) * ((2 / 3) / ((41 / 20) * (D : ℝ))) := by rw [hx1sq]
        _ = 2 / 3 := by field_simp [hDpos.ne']
    rw [heq]

/-- `w16StepDataExistence` from `w18StepGap`. -/
theorem w16StepDataExistence_of_gap (hgap : w18StepGap) : w16StepDataExistence := by
  constructor
  · intro M q hadm hpmax hβ D hD hgt hres hσ2
    have hMq0 : M * q ≠ 0 := by
      obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
      exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
    exact w18_stepdata_of_gap hMq0 (by omega) (Nat.mem_properDivisors.mp hD).1 hgt hσ2
      (hgap.1 M q hadm hpmax hβ D hD hgt hres hσ2)
  · intro M q hadm hpmax hβ D hD hgt hres hσ2
    have hMq0 : M * q ≠ 0 := by
      obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
      exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
    exact w18_stepdata_of_gap hMq0 (by omega) (Nat.mem_properDivisors.mp hD).1 hgt hσ2
      (hgap.2 M q hadm hpmax hβ D hD hgt hres hσ2)

/-- Headline modulo `w18StepGap` instead of `w18StepCore`. -/
theorem w18_w8FitExc_of_gap (hliftcore : w18ExactSumCore)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hstepgap : w18StepGap) (hdelta1q : w18Delta1QD)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w17_w8FitExc_of_components (w17ExactSumLiftSmallSigma_of_core hliftcore)
    hmidA hmidB (w16StepDataExistence_of_gap hstepgap)
    (w16Delta1SquareExclusion_of_q hdelta1q) hwindowQ

end Erdos470
