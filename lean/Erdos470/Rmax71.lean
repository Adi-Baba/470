import Erdos470.RmaxLift
import Mathlib.Tactic

/-! Wave6 W6-D scratch component: (Rmax71) arithmetic/endpoint lemmas.
Imports integrated `Erdos470.RmaxLift` (w508 relaxation/lift/stepcost/Pade).
Proves: 71-threshold first-failure propagation (slack recursion, constant-free),
quantitative Pade endpoints phi/g/h (needed at D>10^8 to beat the -49 deficit),
mu0=41/20 numeric comparisons (narrow cases), and the Delta>=1962 / small-Delta
arithmetic used in wave6_05_Rmax71.md. No sorry. -/

namespace Erdos470

/-! ## 71-first-failure propagation (constant-free recursion) -/

/-- Propagation at threshold 71: consecutive divisors, `slack(D') >= 71` and
`D <= 2D'` imply `slack(D) >= 71`. -/
theorem w606_slack71_of_le {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hprev : 71 ≤ slack M D') (hle : (D : ℤ) ≤ 2 * (D' : ℤ)) :
    71 ≤ slack M D := by
  rw [slack_rec_of_consecutive h]
  linarith

/-- First failure at threshold 71 forces a doubling gap: `slack(D') >= 71`,
`slack(D) < 71`, consecutive, imply `2D' < D`. -/
theorem w606_gap_of_slack71_fail {M D' D : ℕ} (h : ConsecutiveDivisors M D' D)
    (hprev : 71 ≤ slack M D') (hfail : slack M D < 71) :
    2 * (D' : ℤ) < (D : ℤ) ∧ slack M D' < (D : ℤ) - 2 * (D' : ℤ) + 71 := by
  have hrec := slack_rec_of_consecutive h
  constructor <;> linarith

/-! ## Quantitative Pade endpoints (phi(57/50), g(57/50), h(Imin)) -/

theorem w606_phi57_quant : (16 / 1000 : ℝ)
    ≤ 4 * (57 / 50) - 17 / 3 + 2 * Real.log (2 / (57 / 50 : ℝ)) := by
  have hlog := w508_padeLB_le_log_rat (t := 100 / 57) (by norm_num)
  have harg : ((100 / 57 : ℚ) : ℝ) = (100 / 57 : ℝ) := by norm_num
  rw [harg] at hlog
  have harg2 : (2 : ℝ) / (57 / 50) = 100 / 57 := by norm_num
  rw [harg2]
  have hq : (16 / 1000 : ℚ) ≤ 4 * (57 / 50) - 17 / 3 + 2 * w508PadeLB (100 / 57) := by
    norm_num [w508PadeLB]
  have hr : ((16 / 1000 : ℚ) : ℝ)
      ≤ (((4 * (57 / 50) - 17 / 3 + 2 * w508PadeLB (100 / 57) : ℚ)) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w606_g57_quant : (48 / 100 : ℝ)
    ≤ (57 / 50) - 2 + (12 / 5) * Real.log (2 / (57 / 50 : ℝ)) := by
  have hlog := w508_padeLB_le_log_rat (t := 100 / 57) (by norm_num)
  have harg : ((100 / 57 : ℚ) : ℝ) = (100 / 57 : ℝ) := by norm_num
  rw [harg] at hlog
  have harg2 : (2 : ℝ) / (57 / 50) = 100 / 57 := by norm_num
  rw [harg2]
  have hq : (48 / 100 : ℚ) ≤ (57 / 50) - 2 + (12 / 5) * w508PadeLB (100 / 57) := by
    norm_num [w508PadeLB]
  have hr : ((48 / 100 : ℚ) : ℝ)
      ≤ ((((57 / 50) - 2 + (12 / 5) * w508PadeLB (100 / 57) : ℚ)) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w606_hImin_quant : (38 / 1000 : ℝ) ≤ 4 * (w508Imin : ℝ) - 29 / 5
    + (12 / 5) * Real.log (2 / (w508Imin : ℝ)) := by
  have hlog := w508_padeLB_le_log_rat (t := 2 / w508Imin) (by norm_num [w508Imin])
  have harg : ((2 / w508Imin : ℚ) : ℝ) = 2 / (w508Imin : ℝ) := by push_cast; ring
  rw [harg] at hlog
  have hq : (38 / 1000 : ℚ)
      ≤ 4 * w508Imin - 29 / 5 + (12 / 5) * w508PadeLB (2 / w508Imin) := by
    norm_num [w508Imin, w508PadeLB]
  have hr : ((38 / 1000 : ℚ) : ℝ)
      ≤ (((4 * w508Imin - 29 / 5 + (12 / 5) * w508PadeLB (2 / w508Imin) : ℚ)) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

/-! ## mu0 = 41/20 numeric comparisons (narrow cases; full list in script) -/

theorem w606_mu_750_361 : (41 / 20 : ℚ) < 750 / 361 := by norm_num
theorem w606_mu_23_11 : (41 / 20 : ℚ) < 23 / 11 := by norm_num
theorem w606_mu_1053_437 : (41 / 20 : ℚ) < 1053 / 437 := by norm_num
theorem w606_mu_56_23 : (41 / 20 : ℚ) < 56 / 23 := by norm_num
theorem w606_mu_49_23 : (41 / 20 : ℚ) < 49 / 23 := by norm_num
theorem w606_mu_108_35 : (41 / 20 : ℚ) < 108 / 35 := by norm_num
theorem w606_mu_1548_437 : (41 / 20 : ℚ) < 1548 / 437 := by norm_num
theorem w606_mu_750_323 : (41 / 20 : ℚ) < 750 / 323 := by norm_num
theorem w606_mu_small_750_312 : (12 / 5 : ℚ) < 750 / 312 := by norm_num
theorem w606_mu_small_1053_437 : (12 / 5 : ℚ) < 1053 / 437 := by norm_num

/-! ## Delta split arithmetic (mu0=41/20) -/

/-- Large-Delta: `(41/20)*(Delta-2)/2 - Delta - 47 >= 0` for `Delta >= 1962`. -/
theorem w606_delta_large {Δ : ℝ} (hΔ : 1962 ≤ Δ) :
    0 ≤ (41 / 20) * (Δ - 2) / 2 - Δ - 47 := by linarith

/-- Small-Delta discreteness bound: `(1961+47)^2 < (41/20)*10^8*(2/3)`. -/
theorem w606_delta_small : (2008 : ℚ) ^ 2 < (41 / 20) * 10 ^ 8 * (2 / 3) := by norm_num

/-- Consequence at D=10^8 for the phi endpoint: `10^8 * (16/1000) > 49`. -/
theorem w606_phi_at_1e8 : (49 : ℝ) < 10 ^ 8 * (16 / 1000) := by norm_num

end Erdos470
