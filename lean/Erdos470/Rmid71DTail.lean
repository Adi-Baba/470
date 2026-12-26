import Erdos470.RmaxLift
import Mathlib.Tactic

/-! Wave9 W9-C scratch Lean component: (Rmid71-D) e>10^8 gap arithmetic.
See wave9_03_rmid71Dtail.md. No sorry. -/

namespace Erdos470

/-- Pure gap inequality fails without the new-3 branch at (Theta,y)=(29/15,19/10). -/
theorem w903_gap_false_no_new3 :
    (41 / 20 : ℝ) * Real.log ((29 / 15 : ℝ) / (19 / 10)) < 1 / 10
    ∧ (1 / 23 : ℝ) < 1 / 10 := by
  have hlog : Real.log ((29 / 15 : ℝ) / (19 / 10)) ≤ (29 / 15 : ℝ) / (19 / 10) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  constructor
  · have h2 : (29 / 15 : ℝ) / (19 / 10) - 1 = 1 / 57 := by norm_num
    rw [h2] at hlog
    nlinarith [hlog]
  · norm_num

/-- Pure gap inequality fails even WITH all three branches at (Theta,y)=(5/3,6/5). -/
theorem w903_gap_false_with_new3 :
    (41 / 20 : ℝ) * Real.log ((5 / 3 : ℝ) / (6 / 5)) < 4 / 5
    ∧ (1 / 23 : ℝ) < 4 / 5 ∧ 3 * ((6 / 5 : ℝ) - 1) < 4 / 5 := by
  have hlog : Real.log ((5 / 3 : ℝ) / (6 / 5)) ≤ (5 / 3 : ℝ) / (6 / 5) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  refine ⟨?_, by norm_num, by norm_num⟩
  have h2 : (5 / 3 : ℝ) / (6 / 5) - 1 = 7 / 18 := by norm_num
  rw [h2] at hlog
  nlinarith [hlog]

/-- Excess monotonicity: for `0 < y ≤ y1`, `y1 < 41/20`, `E(y1) ≤ E(y)` where
`E(y) = (41/20)*log(Theta/y) - (2-y)`. -/
theorem w903_excess_mono {Th y y1 : ℝ} (hTh : Th ≠ 0) (hy : 0 < y) (hy1 : y ≤ y1)
    (hy1lt : y1 < 41 / 20) :
    (41 / 20 : ℝ) * Real.log (Th / y1) - (2 - y1)
      ≤ (41 / 20 : ℝ) * Real.log (Th / y) - (2 - y) := by
  have hy1pos : 0 < y1 := lt_of_lt_of_le hy hy1
  have h1 : Real.log (Th / y) = Real.log Th - Real.log y :=
    Real.log_div hTh (ne_of_gt hy)
  have h2 : Real.log (Th / y1) = Real.log Th - Real.log y1 :=
    Real.log_div hTh (ne_of_gt hy1pos)
  have h3 : Real.log (y1 / y) = Real.log y1 - Real.log y :=
    Real.log_div (ne_of_gt hy1pos) (ne_of_gt hy)
  have hlb : (1 : ℝ) - (y1 / y)⁻¹ ≤ Real.log (y1 / y) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  have hinv : (y1 / y)⁻¹ = y / y1 := by field_simp
  rw [hinv] at hlb
  have hcoeff : (0 : ℝ) ≤ (y1 - y) * ((41 / 20) / y1 - 1) := by
    have ha : (0 : ℝ) ≤ y1 - y := by linarith
    have hb : (0 : ℝ) ≤ (41 / 20 : ℝ) / y1 - 1 := by
      rw [sub_nonneg, le_div_iff₀ hy1pos]
      nlinarith [hy1lt]
    exact mul_nonneg ha hb
  have hdiff : (41 / 20 : ℝ) * (1 - y / y1) - (y1 - y)
      = (y1 - y) * ((41 / 20) / y1 - 1) := by
    field_simp
  linarith [hlb, hcoeff, hdiff, h1, h2, h3]

/-- 47/e margin at e=10^8. -/
theorem w903_47_over_1e8 : (47 : ℝ) / 10 ^ 8 < 1 / 100 := by norm_num

theorem w903_excess_53 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((5 / 3 : ℝ) / (259 / 250)) - (2 - 259 / 250) := by
  have hlog := w508_padeLB_le_log_rat (t := 1250 / 777) (by norm_num)
  have harg : ((1250 / 777 : ℚ) : ℝ) = (5 / 3 : ℝ) / (259 / 250) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (1250 / 777) - (2 - 259 / 250) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (1250 / 777) - (2 - 259 / 250) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_74 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((7 / 4 : ℝ) / (23 / 20)) - (2 - 23 / 20) := by
  have hlog := w508_padeLB_le_log_rat (t := 35 / 23) (by norm_num)
  have harg : ((35 / 23 : ℚ) : ℝ) = (7 / 4 : ℝ) / (23 / 20) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (35 / 23) - (2 - 23 / 20) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (35 / 23) - (2 - 23 / 20) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_116 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((11 / 6 : ℝ) / (129 / 100)) - (2 - 129 / 100) := by
  have hlog := w508_padeLB_le_log_rat (t := 550 / 387) (by norm_num)
  have harg : ((550 / 387 : ℚ) : ℝ) = (11 / 6 : ℝ) / (129 / 100) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (550 / 387) - (2 - 129 / 100) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (550 / 387) - (2 - 129 / 100) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_137 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((13 / 7 : ℝ) / (669 / 500)) - (2 - 669 / 500) := by
  have hlog := w508_padeLB_le_log_rat (t := 6500 / 4683) (by norm_num)
  have harg : ((6500 / 4683 : ℚ) : ℝ) = (13 / 7 : ℝ) / (669 / 500) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (6500 / 4683) - (2 - 669 / 500) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (6500 / 4683) - (2 - 669 / 500) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_179 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((17 / 9 : ℝ) / (176 / 125)) - (2 - 176 / 125) := by
  have hlog := w508_padeLB_le_log_rat (t := 2125 / 1584) (by norm_num)
  have harg : ((2125 / 1584 : ℚ) : ℝ) = (17 / 9 : ℝ) / (176 / 125) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (2125 / 1584) - (2 - 176 / 125) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (2125 / 1584) - (2 - 176 / 125) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_1910 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((19 / 10 : ℝ) / (287 / 200)) - (2 - 287 / 200) := by
  have hlog := w508_padeLB_le_log_rat (t := 380 / 287) (by norm_num)
  have harg : ((380 / 287 : ℚ) : ℝ) = (19 / 10 : ℝ) / (287 / 200) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (380 / 287) - (2 - 287 / 200) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (380 / 287) - (2 - 287 / 200) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_2312 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((23 / 12 : ℝ) / (1479 / 1000)) - (2 - 1479 / 1000) := by
  have hlog := w508_padeLB_le_log_rat (t := 5750 / 4437) (by norm_num)
  have harg : ((5750 / 4437 : ℚ) : ℝ) = (23 / 12 : ℝ) / (1479 / 1000) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (5750 / 4437) - (2 - 1479 / 1000) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (5750 / 4437) - (2 - 1479 / 1000) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

theorem w903_excess_2915 : (1 / 100 : ℝ)
    ≤ (41 / 20 : ℝ) * Real.log ((29 / 15 : ℝ) / (191 / 125)) - (2 - 191 / 125) := by
  have hlog := w508_padeLB_le_log_rat (t := 725 / 573) (by norm_num)
  have harg : ((725 / 573 : ℚ) : ℝ) = (29 / 15 : ℝ) / (191 / 125) := by norm_num
  rw [harg] at hlog
  have hq : (1 / 100 : ℚ) ≤ (41 / 20) * w508PadeLB (725 / 573) - (2 - 191 / 125) := by
    norm_num [w508PadeLB]
  have hr : ((1 / 100 : ℚ) : ℝ)
      ≤ (((41 / 20) * w508PadeLB (725 / 573) - (2 - 191 / 125) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

end Erdos470
