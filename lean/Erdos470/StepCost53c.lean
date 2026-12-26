import Erdos470.StepCost53b
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-17 W17-A (H2 Phase 4): sub-Prop attacks on `w16_w8FitExc` components

1. `w16DeltaWindow`: **vacuous for `q ∤ D`** — `I(D) ≤ I(M) < 2` (integrated
   admissibility `I M < 2` + monotonicity of prime-power factors under `∣`),
   contradicting `2D ≤ σ(D)`. Hence `w16DeltaWindow` reduces to the `q∣D`
   window `w17DeltaWindowQ` (`w16DeltaWindow_of_q`). The `q∣D` window is
   `E(D'q) = (q+1)σ(D') − 2qD' ∈ [0,52]` for `D' ∣ M`, `D' < M` — face-grid
   verified computationally (`wave17_05_window.py`, exact Fractions, chunked);
   remains a named Prop in Lean.
2. `w16ExactSumLift`: proved in the case `σ(D) ≥ 2D+53/51`
   (`w17_exactSum_of_sigma_ge`: exact sum ≥ `σ(d_p)·σ(p^i) = σ(D)` via
   `Ψ'_{A_p}(d_p) ≥ σ(d_p)` and monotonicity in the bound); reduces to
   `w17ExactSumLiftSmallSigma` (`σ(D) < 2D+53/51` lift case).
3. Δ=1: slack `≥23` at `σ(D)+1=2D` (`w17_slack_ge_23_of_delta1`); exclusion
   itself remains `w16Delta1SquareExclusion` (parity integrated).
4. StepData μ certificates: `w17_mu_certificates` (all integrated `w606_mu_*` /
   `w807_mu_q*` numerics rechecked); existence core remains
   `w16StepDataExistence`.
5. Mid checker: instances counted exactly (`wave17_05_counts.py`); frontier
   reduction `w17_Psi_frontier` (Ψ′ depends only on the `D`-capped pattern).

Headline: `w17_w8FitExc_of_components` modulo exactly
`w17ExactSumLiftSmallSigma`, `w16MidCheckerA`, `w16MidCheckerB`,
`w16StepDataExistence`, `w16Delta1SquareExclusion`, `w17DeltaWindowQ`.
No `sorry`, no `native_decide`, no enumeration run in Lean.
-/

namespace Erdos470

open Finset

/-! ## 1. `I`-monotonicity and the `q∤D` window vacuity -/

/-- Prime-power factor monotonicity: `σ(p^v)/p^v ≤ σ(p^w)/p^w` for `v ≤ w`. -/
theorem w17_factor_mono {p : ℕ} (hp : p.Prime) {v w : ℕ} (hvw : v ≤ w) :
    (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) ≤ (sigma (p ^ w) : ℚ) / (p ^ w : ℚ) := by
  rw [w15_sigma_pow_div hp, w15_sigma_pow_div hp]
  apply mul_le_mul_of_nonneg_left
  · have h1 : (1 : ℚ) / (p : ℚ) ^ (w + 1) ≤ 1 / (p : ℚ) ^ (v + 1) := by
      apply one_div_le_one_div_of_le
        (pow_pos (by exact_mod_cast hp.pos) _)
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
    linarith
  · have h1p : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
    apply div_nonneg (by positivity) (by linarith)

/-- `I` is monotone under divisibility. -/
theorem w17_I_le_of_dvd {D M : ℕ} (hM : M ≠ 0) (hD0 : D ≠ 0) (hDM : D ∣ M) :
    I D ≤ I M := by
  rw [w508_I_eq_prod hD0, w508_I_eq_prod hM]
  have hsub : D.primeFactors ⊆ M.primeFactors := Nat.primeFactors_mono hDM hM
  have heq : (∏ p ∈ M.primeFactors,
        (sigma (p ^ D.factorization p) : ℚ) / (p ^ D.factorization p : ℚ)) =
      ∏ p ∈ D.primeFactors,
        (sigma (p ^ D.factorization p) : ℚ) / (p ^ D.factorization p : ℚ) := by
    apply Eq.symm
    apply Finset.prod_subset hsub
    intro p _ hpD
    have hv0 : D.factorization p = 0 := by
      by_contra hne
      apply hpD
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    rw [hv0]
    simp
  rw [← heq]
  apply Finset.prod_le_prod
  · intro p _
    positivity
  · intro p hp
    exact w17_factor_mono (Nat.prime_of_mem_primeFactors hp)
      ((Nat.factorization_le_iff_dvd hD0 hM).mpr hDM p)

/-- Window vacuity for `q ∤ D`: `I(D) ≤ I(M) < 2` contradicts `2D ≤ σ(D)`. -/
theorem w17_window_false_of_not_dvd {M q D : ℕ} (hadm : w606Adm M q)
    (hDMq : D ∣ M * q) (hqnD : ¬ q ∣ D) (hD0 : 0 < D) (h2 : 2 * D ≤ sigma D) :
    False := by
  obtain ⟨hq, hqn, -, hM0, -, -, -, hIhi⟩ := hadm
  have hMne : M ≠ 0 := Nat.ne_of_gt hM0
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqnD).symm
    exact hcop.dvd_of_dvd_mul_right hDMq
  have hIle := w17_I_le_of_dvd hMne (by omega) hDM
  have hIlt : I D < 2 := lt_of_le_of_lt hIle hIhi
  have hσlt : (sigma D : ℚ) < 2 * (D : ℚ) := by
    have hDeq : (sigma D : ℚ) = (D : ℚ) * I D := by
      unfold I
      field_simp
    have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD0
    rw [hDeq]
    have hlt := mul_lt_mul_of_pos_left hIlt hDpos
    linarith [hlt]
  have hσltN : sigma D < 2 * D := by exact_mod_cast hσlt
  omega

/-- Remaining window: only `q ∣ D` can occur. -/
def w17DeltaWindowQ : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (77 : ℤ) ≤ slack (M * q) D) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D → (75 : ℤ) ≤ slack (M * q) D)

/-- `w16DeltaWindow` from `w17DeltaWindowQ` + `q∤D` vacuity. -/
theorem w16DeltaWindow_of_q (hqwin : w17DeltaWindowQ) : w16DeltaWindow := by
  constructor
  · intro M q hadm hpmax hβ D hD hgt hres hge hle
    by_cases hqD : q ∣ D
    · exact hqwin.1 M q hadm hpmax hβ D hD hgt hres hge hle hqD
    · exact (w17_window_false_of_not_dvd hadm (Nat.mem_properDivisors.mp hD).1
        hqD (by omega) hge).elim
  · intro M q hadm hpmax hβ D hD hgt hres hge hle
    by_cases hqD : q ∣ D
    · exact hqwin.2 M q hadm hpmax hβ D hD hgt hres hge hle hqD
    · exact (w17_window_false_of_not_dvd hadm (Nat.mem_properDivisors.mp hD).1
        hqD (by omega) hge).elim

/-! ## 2. Exact-sum lift in the `σ(D) ≥ 2D+K` case -/

theorem w17_Psi_le_of_le {A x y : ℕ} (h : x ≤ y) : Psi A (x + 1) ≤ Psi A (y + 1) := by
  rw [Psi_eq_sum_filter A x, Psi_eq_sum_filter A y]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, le_trans he.2 h⟩
  · intro e _ _
    exact Nat.zero_le e

/-- Exact sum at `p` is `≥ σ(D)`: hence `≥ 2D+K` when `σ(D) ≥ 2D+K`. -/
theorem w17_exactSum_of_sigma_ge {N D p K : ℕ} (hN : N ≠ 0) (hD0 : D ≠ 0)
    (hp : p.Prime) (hDN : D ∣ N) (hpD : p ∣ D) (hσ : 2 * D + K ≤ sigma D) :
    2 * D + K ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
      p ^ (D.factorization p - t)
        * Psi (w8Cofactor N p) (w8Cofactor D p * p ^ t + 1) := by
  obtain ⟨hA0, hpA, hNeq, hDeq, hia⟩ := w15_decomp_eq hN hD0 hp hDN
  obtain ⟨-, hpd, -, -, -⟩ := w15_decomp_eq hD0 hD0 hp (dvd_refl D)
  have hposi : 0 < D.factorization p :=
    hp.factorization_pos_of_dvd hD0 hpD
  have hposa : 0 < N.factorization p :=
    hp.factorization_pos_of_dvd hN (dvd_trans hpD hDN)
  have hcop1 : Nat.Coprime (w8Cofactor D p) p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
  have hcopi : Nat.Coprime (w8Cofactor D p) (p ^ D.factorization p) :=
    (Nat.coprime_pow_right_iff hposi _ _).mpr hcop1
  have hcopa : Nat.Coprime (w8Cofactor D p) (p ^ N.factorization p) :=
    (Nat.coprime_pow_right_iff hposa _ _).mpr hcop1
  have hdA : w8Cofactor D p ∣ w8Cofactor N p := by
    apply hcopa.dvd_of_dvd_mul_right
    rw [← hNeq]
    refine dvd_trans ?_ hDN
    exact ⟨p ^ D.factorization p, hDeq⟩
  have hdpos : 0 < w8Cofactor D p := by
    by_contra h0
    have hz : w8Cofactor D p = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hDeq
    simp at hDeq
    exact hD0 hDeq
  calc 2 * D + K ≤ sigma D := hσ
    _ = sigma (w8Cofactor D p) * sigma (p ^ D.factorization p) := by
        conv_lhs => rw [hDeq]
        exact sigma_mul_of_coprime hcopi
    _ = ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t) * sigma (w8Cofactor D p) := by
        rw [sigma_prime_pow_sum hp, Finset.mul_sum, ← Finset.sum_mul,
          show (∑ t ∈ Finset.range (D.factorization p + 1), p ^ (D.factorization p - t)) =
            ∑ t ∈ Finset.range (D.factorization p + 1), p ^ t from
            Finset.sum_range_reflect (fun t => p ^ t) (D.factorization p + 1),
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t) *
            Psi (w8Cofactor N p) (w8Cofactor D p * p ^ t + 1) := by
        apply Finset.sum_le_sum
        intro t _
        apply Nat.mul_le_mul_left
        refine le_trans (w15_Psi_ge_sigma hA0 hdpos hdA) (w17_Psi_le_of_le ?_)
        nth_rewrite 1 [← mul_one (w8Cofactor D p)]
        exact Nat.mul_le_mul_left _ (Nat.one_le_pow t p hp.pos)

/-- Remaining exact-sum lift case: `σ(D) < 2D+53/51`. -/
def w17ExactSumLiftSmallSigma : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → w8LiftCase D →
      sigma D < 2 * D + 53 →
      ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
        2 * D + 53 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 47 < D → 276 < D → w8LiftCase D →
      sigma D < 2 * D + 51 →
      ∃ p, p.Prime ∧ p ∣ D ∧ w8Cofactor D p < 12 * p ∧
        2 * D + 51 ≤ ∑ t ∈ Finset.range (D.factorization p + 1),
          p ^ (D.factorization p - t)
            * Psi (w8Cofactor (M * q) p) (w8Cofactor D p * p ^ t + 1))

/-- Full exact-sum lift from the small-`σ` sub-Prop + `w17_exactSum_of_sigma_ge`. -/
theorem w16ExactSumLift_of_smallSigma (hsmall : w17ExactSumLiftSmallSigma) :
    w16ExactSumLift := by
  constructor
  · intro M q hadm hpmax hβ D hD h47 h276 hlift
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hMq0 : M * q ≠ 0 := by
      obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
      exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
    by_cases hσ : 2 * D + 53 ≤ sigma D
    · exact ⟨p, hp, hpD, hdlt,
        w17_exactSum_of_sigma_ge hMq0 (by omega) hp (Nat.mem_properDivisors.mp hD).1 hpD hσ⟩
    · exact hsmall.1 M q hadm hpmax hβ D hD h47 h276 ⟨p, hp, hpD, hdlt⟩ (by omega)
  · intro M q hadm hpmax hβ D hD h47 h276 hlift
    obtain ⟨p, hp, hpD, hdlt⟩ := hlift
    have hMq0 : M * q ≠ 0 := by
      obtain ⟨hq, -, -, hM0, -, -, -, -⟩ := hadm
      exact mul_ne_zero (Nat.ne_of_gt hM0) hq.ne_zero
    by_cases hσ : 2 * D + 51 ≤ sigma D
    · exact ⟨p, hp, hpD, hdlt,
        w17_exactSum_of_sigma_ge hMq0 (by omega) hp (Nat.mem_properDivisors.mp hD).1 hpD hσ⟩
    · exact hsmall.2 M q hadm hpmax hβ D hD h47 h276 ⟨p, hp, hpD, hdlt⟩ (by omega)

/-! ## 3. Δ=1 partial: slack ≥ 23 -/

theorem w17_slack_ge_23_of_delta1 {N D : ℕ} (hN : N ≠ 0) (hD0 : 0 < D) (hDN : D ∣ N)
    (hΔ : sigma D + 1 = 2 * D) : (23 : ℤ) ≤ slack N D := by
  have h1 := w15_slack_ge_sigma_sub hN hD0 hDN
  have h2 : (sigma D : ℤ) + 1 = 2 * (D : ℤ) := by exact_mod_cast hΔ
  linarith

/-! ## 4. μ certificates (integrated numerics, rechecked) -/

theorem w17_mu_certificates :
    (41 / 20 : ℚ) ≤ 361 / 176 ∧ (41 / 20 : ℚ) ≤ 529 / 258 ∧
    (41 / 20 : ℚ) ≤ 841 / 410 ∧ (41 / 20 : ℚ) ≤ 961 / 468 ∧
    (41 / 20 : ℚ) ≤ 37 / 17 ∧ (41 / 20 : ℚ) < 750 / 361 ∧
    (41 / 20 : ℚ) < 23 / 11 ∧ (41 / 20 : ℚ) < 1053 / 437 ∧
    (41 / 20 : ℚ) < 56 / 23 ∧ (41 / 20 : ℚ) < 49 / 23 ∧
    (41 / 20 : ℚ) < 108 / 35 ∧ (41 / 20 : ℚ) < 1548 / 437 ∧
    (41 / 20 : ℚ) < 750 / 323 ∧ (12 / 5 : ℚ) < 750 / 312 ∧
    (12 / 5 : ℚ) < 1053 / 437 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## 5. Mid frontier -/

/-- Frontier form: `Ψ'_Mc(D)` depends only on the `D`-capped pattern. -/
theorem w17_Psi_frontier {Mc D : ℕ} (hMc : Mc ≠ 0) :
    Psi Mc (D + 1) = Psi (w508Capped Mc D) (D + 1) :=
  w16_Psi_eq_capped hMc le_rfl

/-! ## 6. Updated headline -/

theorem w17_w8FitExc_of_components (hlift : w17ExactSumLiftSmallSigma)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hdata : w16StepDataExistence) (hdelta1 : w16Delta1SquareExclusion)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w16_w8FitExc (w16ExactSumLift_of_smallSigma hlift) hmidA hmidB hdata hdelta1
    (w16DeltaWindow_of_q hwindowQ)

end Erdos470
