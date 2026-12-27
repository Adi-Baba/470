import Erdos470.StepCost53d
import Mathlib.Tactic

/-!
# Wave18-20 (claim D follow-up): generic Φ₅ window bounds for grid combos.

`w18_I_formula` (StepCost53d:22) gives `I(D') = Sinf · ∏(1-u_p)`,
`u_p = p^{-(e_p+1)}`. Window `E(D') ∈ [0,K]` (ℚ form) is exactly
`T ≤ Sinf·∏(1-u)` and `Sinf·∏(1-u)·(q+1) ≤ 2q + K/D'`, `T = 2q/(q+1)`.
Exclusion of a combo = branch-and-bound on exponent boxes using only
monotonicity of `∏(1-u_p)` in each `e_p` (factors decrease as `e_p` grows)
against these two bounds; leaves are single corner certs (`norm_num`).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem w20g_prod_bounds {S : Finset ℕ} {q K D' : ℕ}
    (hSprime : ∀ p ∈ S, p.Prime) (hD'0 : D' ≠ 0) (hsupp : D'.primeFactors = S)
    (hE0 : (0 : ℚ) ≤ ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ))
    (hEK : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ (K : ℚ)) :
    (2 * (q : ℚ) / ((q : ℚ) + 1)) ≤
      (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
      ∏ p ∈ S, (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) ∧
    (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
      (∏ p ∈ S, (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) *
      ((q : ℚ) + 1) ≤ 2 * (q : ℚ) + (K : ℚ) / (D' : ℚ) := by
  have hσeq' : (sigma D' : ℚ) = (D' : ℚ) * I D' := by
    have hD'Q : (D' : ℚ) ≠ 0 := by exact_mod_cast hD'0
    unfold I
    field_simp [hD'Q]
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  have hq1pos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hIform : I D' = (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
      ∏ p ∈ S, (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1)) := by
    have h := w18_I_formula hD'0
    rw [hsupp] at h
    rw [h]
    congr 1
  have hIlo : 2 * (q : ℚ) / ((q : ℚ) + 1) ≤ I D' := by
    rw [div_le_iff₀ hq1pos]
    have h1 : (0 : ℚ) ≤ (D' : ℚ) * (I D' * ((q : ℚ) + 1)) - (D' : ℚ) * (2 * (q : ℚ)) := by
      rw [hσeq'] at hE0
      linarith [hE0]
    have h2 := le_of_mul_le_mul_left (show (D' : ℚ) * (2 * (q : ℚ)) ≤
        (D' : ℚ) * (I D' * ((q : ℚ) + 1)) by linarith [h1]) hD'pos
    linarith [h2]
  have hIhi2 : I D' * ((q : ℚ) + 1) ≤ 2 * (q : ℚ) + (K : ℚ) / (D' : ℚ) := by
    have hD'Q : (D' : ℚ) ≠ 0 := ne_of_gt hD'pos
    have hKD : (D' : ℚ) * ((K : ℚ) / (D' : ℚ)) = (K : ℚ) := by field_simp [hD'Q]
    have h1 : (D' : ℚ) * (I D' * ((q : ℚ) + 1)) ≤
        (D' : ℚ) * (2 * (q : ℚ) + (K : ℚ) / (D' : ℚ)) := by
      rw [mul_add (D' : ℚ) (2 * (q : ℚ)) ((K : ℚ) / (D' : ℚ)), hKD]
      have hEK2 := hEK
      rw [hσeq'] at hEK2
      linarith [hEK2]
    exact le_of_mul_le_mul_left h1 hD'pos
  constructor
  · linarith [hIlo, hIform]
  · have heq : (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) *
        (∏ p ∈ S, (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) *
        ((q : ℚ) + 1) = I D' * ((q : ℚ) + 1) := by
      rw [hIform]
    rw [heq]
    exact hIhi2

end Erdos470
