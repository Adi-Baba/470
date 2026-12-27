import Erdos470.StepCost53e
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6) rest: divisor-pairing lower bound for `Ψ'_M(D/q)`, StepGap assembly

`Ψ'_M(D/q) ≥ Σ_{d∣D, d≤D/q} d = D·Σ_{e∣D, e≥q} 1/e` (divisor pairing `d↔D/d`)
for `D∣M`, proved here as `w19_Psi_ge_pairing`. For `q∤D` the gap
`Ψ'_{Mq}(D)−σ(D) ≥ q·Ψ'_M(D/q)` (via `slack_mul_prime` + `Ψ'_M(D)≥σ(D)`)
then reduces `w18StepGap` to the numeric pairing inequality
`w19PairingNumeric` (q∤D clause) plus the direct gap form (q∣D clause).
Headline `w19_w8FitExc_of_pairing` modulo exactly: `w17DeltaWindowQ`
(window chunks, separate files), `w18ExactSumCore`, `w16MidCheckerA/B`,
`w19PairingNumeric`, `w18Delta1QD`.
-/

namespace Erdos470

open Finset

/-- Pairing lower bound: `Ψ'_M(D/q) ≥ D·Σ_{e∣D, e≥q} 1/e` for `D∣M`. -/
theorem w19_Psi_ge_pairing {M D q : ℕ} (hM : M ≠ 0) (hD0 : 0 < D) (hDM : D ∣ M)
    (hq : 0 < q) :
    (D : ℚ) * (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℚ) / (e : ℚ)) ≤
      (Psi M (D / q + 1) : ℚ) := by
  have hDne : D ≠ 0 := by omega
  have hsub : D.divisors.filter (fun e => e ≤ D / q) ⊆
      M.divisors.filter (fun e => e ≤ D / q) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    rw [Nat.mem_divisors] at he ⊢
    exact ⟨⟨dvd_trans he.1.1 hDM, hM⟩, he.2⟩
  have hsum_le : (∑ d ∈ D.divisors.filter (fun e => e ≤ D / q), (d : ℚ)) ≤
      (Psi M (D / q + 1) : ℚ) := by
    rw [Psi_eq_sum_filter]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => by positivity)
  have hpair : (∑ d ∈ D.divisors.filter (fun e => e ≤ D / q), (d : ℚ)) =
      (D : ℚ) * (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℚ) / (e : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => D / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      rw [Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdvd, hd0⟩, hdle⟩ := hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hD0
      refine ⟨⟨⟨d, (Nat.div_mul_cancel hdvd).symm⟩, hd0⟩, ?_⟩
      rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp hdle
    · intro d1 hd1 d2 hd2 h
      rw [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have e1 : d1 = D / (D / d1) := (Nat.div_div_self hd1.1.1 hDne).symm
      have e2 : d2 = D / (D / d2) := (Nat.div_div_self hd2.1.1 hDne).symm
      rw [e1, e2, h]
    · intro e he
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      obtain ⟨⟨hedvd, hed0⟩, heq⟩ := he
      refine ⟨D / e, ?_, Nat.div_div_self hedvd hDne⟩
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨e, (Nat.div_mul_cancel hedvd).symm⟩, hed0⟩, ?_⟩
      rw [Nat.le_div_iff_mul_le hq]
      exact le_trans (Nat.mul_le_mul_left _ heq) (Nat.div_mul_le_self D e)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdvd := hd.1.1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hD0
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDne
      rw [Nat.cast_div hdvd hdq]
      field_simp
  rw [hpair] at hsum_le
  exact hsum_le

/-- Pairing-numeric core: the remaining numeric inequality behind `w18StepGap`
**⚠ AUDIT 2026-12-27: FALSE AS STATED (q|D/small-support clauses; fails >5x at beta-a supp={13,17},q=19). Superseded by proved w20StepGap (StepCost53h26). Do not discharge.**
(q∤D via pairing sum; q∣D in direct gap form). -/
def w19PairingNumeric : Prop :=
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → ¬ q ∣ D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (q : ℝ) * (D : ℝ) *
          (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℝ) / (e : ℝ))) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → q ∣ D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ)) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → ¬ q ∣ D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (q : ℝ) * (D : ℝ) *
          (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℝ) / (e : ℝ))) ∧
  (∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      sigma D + 2 ≤ 2 * D → q ∣ D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ))

/-- `w18StepGap` from `w19PairingNumeric`: q∤D case via pairing + slack split. -/
theorem w18StepGap_of_pairingNumeric (hnum : w19PairingNumeric) : w18StepGap := by
  have key : ∀ M q D : ℕ, w606Adm M q → D ∈ (M * q).properDivisors →
      100000000 < D → sigma D + 2 ≤ 2 * D →
      ((41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (q : ℝ) * (D : ℝ) *
          (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℝ) / (e : ℝ))) →
      ¬ q ∣ D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
    intro M q D hadm hD hgt hσ2 hnumD hqD
    obtain ⟨hq, hqn, -, hM0, -, -, -, -⟩ := hadm
    have hMne : M ≠ 0 := Nat.ne_of_gt hM0
    have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
    have hDM : D ∣ M := by
      have hcop : Nat.Coprime D q :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
      exact hcop.dvd_of_dvd_mul_right hDdvd
    have hΨ : ((Psi (M * q) (D + 1) : ℕ) : ℤ) =
        (Psi M (D + 1) : ℤ) + (q : ℤ) * (Psi M (D / q + 1) : ℤ) := by
      have h := slack_mul_prime hq hqn hMne D
      unfold slack at h
      linarith [h]
    have hΨR : (Psi (M * q) (D + 1) : ℝ) =
        (Psi M (D + 1) : ℝ) + (q : ℝ) * (Psi M (D / q + 1) : ℝ) := by
      exact_mod_cast hΨ
    have hσR : (sigma D : ℝ) ≤ (Psi M (D + 1) : ℝ) := by
      exact_mod_cast w15_Psi_ge_sigma hMne (by omega) hDM
    have hpairR : (D : ℝ) *
          (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℝ) / (e : ℝ)) ≤
        (Psi M (D / q + 1) : ℝ) := by
      have hQ := w19_Psi_ge_pairing hMne (by omega) hDM hq.pos
      have hR : (((D : ℚ) * (∑ e ∈ D.divisors.filter (fun e => q ≤ e), (1 : ℚ) / (e : ℚ)) : ℚ) : ℝ) ≤
          (((Psi M (D / q + 1) : ℕ) : ℚ) : ℝ) := by exact_mod_cast hQ
      push_cast at hR
      exact hR
    have hqnn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpairR hqnn
    linarith [hΨR, hσR, hmul, hnumD]
  constructor
  · intro M q hadm hpmax hβ D hD hgt hres hσ2
    by_cases hqD : q ∣ D
    · exact hnum.2.1 M q hadm hpmax hβ D hD hgt hres hσ2 hqD
    · exact key M q D hadm hD hgt hσ2
        (hnum.1 M q hadm hpmax hβ D hD hgt hres hσ2 hqD) hqD
  · intro M q hadm hpmax hβ D hD hgt hres hσ2
    by_cases hqD : q ∣ D
    · exact hnum.2.2.2 M q hadm hpmax hβ D hD hgt hres hσ2 hqD
    · exact key M q D hadm hD hgt hσ2
        (hnum.2.2.1 M q hadm hpmax hβ D hD hgt hres hσ2 hqD) hqD

/-- Capped-pattern absorption: capping at `D1` then at `D2 ≤ D1` is capping at `D2`. -/
theorem w19_capped_capped {M D1 D2 : ℕ} (hM : M ≠ 0) (hD : D2 ≤ D1) :
    w508Capped (w508Capped M D1) D2 = w508Capped M D2 := by
  apply Nat.eq_of_factorization_eq (w508Capped_ne_zero (w508Capped_ne_zero hM))
    (w508Capped_ne_zero hM)
  intro p
  rw [w508_factorization_capped, w508CappedFactorization_apply,
    w508_factorization_capped, w508CappedFactorization_apply,
    w508_factorization_capped, w508CappedFactorization_apply]
  have hlog : w508CapExp p D2 ≤ w508CapExp p D1 := Nat.log_mono_right hD
  omega

/-- Headline modulo `w19PairingNumeric` in place of `w18StepGap`. -/
theorem w19_w8FitExc_of_pairing (hliftcore : w18ExactSumCore)
    (hmidA : w16MidCheckerA) (hmidB : w16MidCheckerB)
    (hpairnum : w19PairingNumeric) (hdelta1q : w18Delta1QD)
    (hwindowQ : w17DeltaWindowQ) : w8FitExc :=
  w18_w8FitExc_of_gap hliftcore hmidA hmidB
    (w18StepGap_of_pairingNumeric hpairnum) hdelta1q hwindowQ

end Erdos470
