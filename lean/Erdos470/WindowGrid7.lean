import Erdos470.WindowGrid1
import Erdos470.WindowGrid2
import Erdos470.WindowGrid3
import Erdos470.WindowGrid4
import Erdos470.WindowGrid5
import Erdos470.WindowGrid6
import Mathlib.Tactic

/-!
# Wave18-20 (H2 Phase 8, claim D follow-up): all 23 grid combos excluded.

`w19GridResidualA` (StepCost53f1:23) / `w19GridResidualB_f7` (StepCost53f7:23)
are proved: descent to `D = q·D'` (`w18_descent_q`, wave18_16), window
transfer to `E(D') ∈ [0,K]` (`w18_E_of_window`, wave18_16) via
`σ(D) = (q+1)σ(D')`, then per-combo exclusion. Two combos reuse wave18_16
threshold exclusions; the 21 remaining use Φ₅ box branch-and-bound
(`wave18_20_gridA1/A2/A3/B1/B2`, generic bounds `w20g_prod_bounds`):
each leaf is a single corner cert over a whole exponent sub-box
(monotonicity of `∏(1-p^{-(e_p+1)})` in each `e_p`), internal nodes are
single-exponent threshold splits. No tuple-wise evaluation.

Final: `w20grid_w17DeltaWindowQ_proved : w17DeltaWindowQ` unconditionally
(D > 10^8 part), via wave18_16 assembly `w17DeltaWindowQ_of_grid` over the
integrated f1–f8 chunk theorems. Claim C (`w18Delta1QD`) is closed by
wave18_08 — cited only, not reproved here.
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem w20gridA_proved : w19GridResidualA := by
  intro M q hadm hpmax hβ D hD hgt hres hge hle hqD hmem
  obtain ⟨D', hDeq, hDQ⟩ := hmem
  obtain ⟨hq, hqn, -, hM0, -, -, -, -⟩ := hadm
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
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
  have hqnD' : ¬ q ∣ D' := fun h => hqn (dvd_trans h hD'M)
  have hcop : Nat.Coprime q D' := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqnD'
  have hσeq : sigma D = (q + 1) * sigma D' := by
    rw [hDeq, sigma_mul_of_coprime hcop, sigma_prime q hq]
  obtain ⟨hE0, hEK⟩ := w18_E_of_window hDeq hσeq hge hle
  have hbig' : 100000000 < q * D' := by rw [← hDeq]; exact hgt
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hDQ
  rcases hDQ with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ |
    ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ |
    ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · exact (w18_excl_A_3_7_11_q5 hDeq hs hD'0 hge hle hgt).elim
  · exact (w20grid_A_3_7_13_q5 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_11_13_17_q5 hD'0 hs hE0 hEK hbig').elim
  · exact (w18_excl_A_full_q19 hDeq hs hD'0 hge hle hgt).elim
  · exact (w20grid_A_3_7_11_13_17_q23 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q29 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q31 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q37 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q41 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q43 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q47 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q53 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q59 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_A_3_7_11_13_17_q61 hD'0 hs hE0 hEK hbig').elim

theorem w20gridB_proved : w19GridResidualB_f7 := by
  intro M q hadm hpmax hβ D hD hgt hres hge hle hqD hmem
  obtain ⟨D', hDeq, hDQ⟩ := hmem
  obtain ⟨hq, hqn, -, hM0, -, -, -, -⟩ := hadm
  have hDdvd : D ∣ M * q := (Nat.mem_properDivisors.mp hD).1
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
  have hqnD' : ¬ q ∣ D' := fun h => hqn (dvd_trans h hD'M)
  have hcop : Nat.Coprime q D' := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqnD'
  have hσeq : sigma D = (q + 1) * sigma D' := by
    rw [hDeq, sigma_mul_of_coprime hcop, sigma_prime q hq]
  obtain ⟨hE0, hEK⟩ := w18_E_of_window hDeq hσeq hge hle
  have hbig' : 100000000 < q * D' := by rw [← hDeq]; exact hgt
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hDQ
  rcases hDQ with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ |
    ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · exact (w20grid_B_3_11_17_q5 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_11_19_q5 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_17_19_q5 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_11_17_q7 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_11_17_23_q7 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_11_19_23_q7 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_17_19_23_q7 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_11_17_19_23_q13 hD'0 hs hE0 hEK hbig').elim
  · exact (w20grid_B_3_11_17_19_23_q29 hD'0 hs hE0 hEK hbig').elim

/-- **Claim D closed**: `w17DeltaWindowQ` unconditionally. -/
theorem w20grid_w17DeltaWindowQ_proved : w17DeltaWindowQ :=
  w17DeltaWindowQ_of_grid w20gridA_proved w20gridB_proved

/-- Corollary: full Δ≤0 window Prop. -/
theorem w20grid_w16DeltaWindow_proved : w16DeltaWindow :=
  w16DeltaWindow_of_q w20grid_w17DeltaWindowQ_proved

end Erdos470
