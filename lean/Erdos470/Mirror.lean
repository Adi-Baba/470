import Erdos470.ThmR
import Erdos470.Slack
import Erdos470.Contradiction

/-!
Wave4 W4-A mirror lemma: Ψ\*-growth at a proper divisor `D` is equivalent,
over ℚ, to a lower bound on `M * gFun M (M/D)` involving only the
co-divisor `y = M/D`, the deficiency, `A`, and the batch tail.

`PsiStar M B D = Psi M D + ∑ s ∈ B.filter (D ≤ ·), s` (`ThmR.lean`),
`gFun M y = 2 - 2/y - ∑_{e|M, e<y} 1/e` (`Slack.lean`),
`mul_gFun_eq` (`Slack.lean`): `M * gFun M (M/D) = slack M D + deficiency M - 24`,
`Psi_succ_dvd` (`Contradiction.lean`): `Psi M (D+1) = Psi M D + D` for `D ∣ M`.
-/

namespace Erdos470

open Finset

/-- **Mirror equivalence for Ψ\*-growth (Theorem R growth (G)).**
For `0 < D ∣ M`, growth at `D` for batch `B` and constant `A`,
`D + 2A ≤ PsiStar M B D + 1`, holds iff
`deficiency M + 2A - 1 - tail_B(D) ≤ M * gFun M (M/D)` in ℚ, where
`tail_B(D) = ∑ s ∈ B.filter (D ≤ ·), s`. The right side depends on `D`
only through the co-divisor `y = M/D` (and the tail). -/
theorem psiStarGrowth_iff_mul_gFun {M D A : ℕ} {B : Finset ℕ}
    (hM : 0 < M) (hD0 : 0 < D) (hD : D ∣ M) :
    (D + 2 * A ≤ PsiStar M B D + 1) ↔
      ((deficiency M : ℤ) : ℚ) + 2 * (A : ℚ) - 1
        - ((∑ s ∈ B.filter (D ≤ ·), s : ℕ) : ℚ)
        ≤ (M : ℚ) * gFun M (M / D) := by
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  have hsucc : Psi M (D + 1) = Psi M D + D := Contradiction.Psi_succ_dvd hD hMne
  have hg := mul_gFun_eq hM hD0 hD
  -- unfold slack in hg and push casts
  unfold slack at hg
  have hg1 : (M : ℚ) * gFun M (M / D)
      = ((Psi M (D + 1) : ℤ) : ℚ) - 2 * (D : ℚ) + 24
        + ((deficiency M : ℤ) : ℚ) - 24 := by
    convert hg using 1
    push_cast
    ring
  have hsuccQ : ((Psi M (D + 1) : ℕ) : ℚ) = (Psi M D : ℚ) + (D : ℚ) := by
    exact_mod_cast hsucc
  have hpsi1 : ((Psi M (D + 1) : ℤ) : ℚ) = (Psi M D : ℚ) + (D : ℚ) := by
    push_cast
    exact_mod_cast hsucc
  have hMg : (M : ℚ) * gFun M (M / D)
      = (Psi M D : ℚ) - (D : ℚ) + ((deficiency M : ℤ) : ℚ) := by
    rw [hg1, hpsi1]; ring
  unfold PsiStar
  constructor
  · intro h
    have hQ : ((D + 2 * A : ℕ) : ℚ) ≤ ((Psi M D + ∑ s ∈ B.filter (D ≤ ·), s + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hQ
    rw [← Nat.cast_sum] at hQ
    rw [hMg]
    linarith
  · intro h
    rw [hMg] at h
    have hQ : (D : ℚ) + 2 * (A : ℚ)
        ≤ (Psi M D : ℚ) + ((∑ s ∈ B.filter (D ≤ ·), s : ℕ) : ℚ) + 1 := by linarith
    exact_mod_cast hQ

/-- Corollary: Ψ\*-growth at `D` follows from the Ψ-alone mirror bound
`deficiency M + 2A - 1 ≤ M * gFun M (M/D)` (tail dropped, `tail ≥ 0`). -/
theorem psiStarGrowth_of_mul_gFun {M D A : ℕ} {B : Finset ℕ}
    (hM : 0 < M) (hD0 : 0 < D) (hD : D ∣ M)
    (h : ((deficiency M : ℤ) : ℚ) + 2 * (A : ℚ) - 1 ≤ (M : ℚ) * gFun M (M / D) ) :
    D + 2 * A ≤ PsiStar M B D + 1 := by
  rw [psiStarGrowth_iff_mul_gFun hM hD0 hD]
  have htail : (0 : ℚ) ≤ ((∑ s ∈ B.filter (D ≤ ·), s : ℕ) : ℚ) := by positivity
  linarith

end Erdos470
