import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaA_q29_31)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualA_f3` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualA_f3 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) →
      (77 : ℤ) ≤ slack (M * q) D


def w18delta_A1_7_11_13_q29 : ℚ := (73/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q29_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q29 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q29_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q29 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q29_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q29 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q29_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q29 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q29]

theorem w18gap_A1_7_11_13_q29_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (368/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q29_7 hv1 hv2) hv
  have hγ : (368/7007 : ℚ) = w18delta_A1_7_11_13_q29 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q29_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (712/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q29_11 hv1 hv2) hv
  have hγ : (712/11011 : ℚ) = w18delta_A1_7_11_13_q29 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q29_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (872/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q29_13 hv1 hv2) hv
  have hγ : (872/13013 : ℚ) = w18delta_A1_7_11_13_q29 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q29_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (3424/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q29) (γnew := (3424/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (712/11011 : ℚ) else (368/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (712/11011 : ℚ); norm_num
    · show (0 : ℚ) < (368/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (712/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q29_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (368/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q29_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3424/77077 : ℚ) ≤ (712/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((712/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
    · show (3424/77077 : ℚ) ≤ (368/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((368/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q29_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (608/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q29) (γnew := (608/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (872/13013 : ℚ) else (368/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (872/13013 : ℚ); norm_num
    · show (0 : ℚ) < (368/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (872/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q29_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (368/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (608/13013 : ℚ) ≤ (872/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((872/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
    · show (608/13013 : ℚ) ≤ (368/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((368/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q29_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (8416/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q29) (γnew := (8416/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (872/13013 : ℚ) else (712/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (872/13013 : ℚ); norm_num
    · show (0 : ℚ) < (712/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (872/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q29_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (712/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q29_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (8416/143143 : ℚ) ≤ (872/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((872/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
    · show (8416/143143 : ℚ) ≤ (712/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((712/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q29_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (5536/143143 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q29) (γnew := (5536/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (8416/143143 : ℚ) else if p = 11 then (608/13013 : ℚ) else (3424/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (8416/143143 : ℚ); norm_num
    · show (0 : ℚ) < (608/13013 : ℚ); norm_num
    · show (0 : ℚ) < (3424/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (8416/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q29_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (608/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q29_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (3424/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q29_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q29_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5536/143143 : ℚ) ≤ (8416/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((8416/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
    · show (5536/143143 : ℚ) ≤ (608/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((608/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
    · show (5536/143143 : ℚ) ≤ (3424/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((3424/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q29)); norm_num [w18delta_A1_7_11_13_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q29_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q29 ∨ 1 - w18delta_A1_7_11_13_q29 + (5536/143143 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q29_7_11_13 he

theorem w18win_A1_7_11_13_q29 {M' : ℕ} (hq : Nat.Prime 29) (hqM' : ¬29 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((29 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (29 : ℚ) * (M' : ℚ))
    (hE52 : ((29 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (29 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,13}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q29) (γ := (5536/143143 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
  · intro p hp
    rw [← hsupp] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · rw [w18_I_formula hM'0, hsupp]
  · exact w18_Mprod_of_supp hM'0 hsupp
  · intro i hi
    rw [← hsupp] at hi
    exact (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd hM'0 (Nat.mem_primeFactors.mp hi).2.1
  · apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q29]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_13_q29_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_13_q29_3 hv1 hv2
  · have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_11_17_q29 : ℚ := (215/3927 : ℚ)
theorem w18LBgt_A1_7_11_17_q29_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q29 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q29]

theorem w18LBgt_A1_7_11_17_q29_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q29 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q29_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q29 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q29_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q29 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q29_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q29 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q29]

theorem w18LBle_A1_7_11_17_q29_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q29 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q29_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q29 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q29_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q29 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q29_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (626/35343 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q29_3 hv1 hv2) hv
  have hγ : (626/35343 : ℚ) = w18delta_A1_7_11_17_q29 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q29_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (944/27489 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q29_7 hv1 hv2) hv
  have hγ : (944/27489 : ℚ) = w18delta_A1_7_11_17_q29 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q29_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (2008/43197 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q29_11 hv1 hv2) hv
  have hγ : (2008/43197 : ℚ) = w18delta_A1_7_11_17_q29 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q29_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (3424/66759 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q29_17 hv1 hv2) hv
  have hγ : (3424/66759 : ℚ) = w18delta_A1_7_11_17_q29 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q29_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (956/64141 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q29) (γnew := (956/64141 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (944/27489 : ℚ) else (626/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (944/27489 : ℚ); norm_num
    · show (0 : ℚ) < (626/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (944/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q29_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (626/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (956/64141 : ℚ) ≤ (944/27489 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((944/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (956/64141 : ℚ) ≤ (626/35343 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((626/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q29]
  · exact he

theorem w18gap_A1_7_11_17_q29_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (1264/129591 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q29) (γnew := (1264/129591 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2008/43197 : ℚ) else (626/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2008/43197 : ℚ); norm_num
    · show (0 : ℚ) < (626/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (2008/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q29_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (626/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1264/129591 : ℚ) ≤ (2008/43197 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2008/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (1264/129591 : ℚ) ≤ (626/35343 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((626/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (320/22253 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q29) (γnew := (320/22253 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3424/66759 : ℚ) else (626/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3424/66759 : ℚ); norm_num
    · show (0 : ℚ) < (626/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (3424/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q29_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (626/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (320/22253 : ℚ) ≤ (3424/66759 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3424/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (320/22253 : ℚ) ≤ (626/35343 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((626/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (7936/302379 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q29) (γnew := (7936/302379 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2008/43197 : ℚ) else (944/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2008/43197 : ℚ); norm_num
    · show (0 : ℚ) < (944/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (2008/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q29_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (944/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (7936/302379 : ℚ) ≤ (2008/43197 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((2008/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (7936/302379 : ℚ) ≤ (944/27489 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((944/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (14464/467313 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q29) (γnew := (14464/467313 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (3424/66759 : ℚ) else (944/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3424/66759 : ℚ); norm_num
    · show (0 : ℚ) < (944/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (3424/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q29_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (944/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (14464/467313 : ℚ) ≤ (3424/66759 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((3424/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (14464/467313 : ℚ) ≤ (944/27489 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((944/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (31616/734349 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q29) (γnew := (31616/734349 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (3424/66759 : ℚ) else (2008/43197 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3424/66759 : ℚ); norm_num
    · show (0 : ℚ) < (2008/43197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (3424/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q29_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (2008/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q29_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (31616/734349 : ℚ) ≤ (3424/66759 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((3424/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (31616/734349 : ℚ) ≤ (2008/43197 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2008/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (14752/2116653 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q29) (γnew := (14752/2116653 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (7936/302379 : ℚ) else if p = 7 then (1264/129591 : ℚ) else (956/64141 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (7936/302379 : ℚ); norm_num
    · show (0 : ℚ) < (1264/129591 : ℚ); norm_num
    · show (0 : ℚ) < (956/64141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (7936/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q29_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (1264/129591 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q29_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (956/64141 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q29_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (14752/2116653 : ℚ) ≤ (7936/302379 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((7936/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (14752/2116653 : ℚ) ≤ (1264/129591 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1264/129591 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (14752/2116653 : ℚ) ≤ (956/64141 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((956/64141 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q29]
  · exact he

theorem w18gap_A1_7_11_17_q29_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (37888/3271191 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q29) (γnew := (37888/3271191 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (14464/467313 : ℚ) else if p = 7 then (320/22253 : ℚ) else (956/64141 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (14464/467313 : ℚ); norm_num
    · show (0 : ℚ) < (320/22253 : ℚ); norm_num
    · show (0 : ℚ) < (956/64141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (14464/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q29_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (320/22253 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q29_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (956/64141 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q29_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (37888/3271191 : ℚ) ≤ (14464/467313 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((14464/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (37888/3271191 : ℚ) ≤ (320/22253 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((320/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (37888/3271191 : ℚ) ≤ (956/64141 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((956/64141 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (4736/734349 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q29) (γnew := (4736/734349 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (31616/734349 : ℚ) else if p = 11 then (320/22253 : ℚ) else (1264/129591 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (31616/734349 : ℚ); norm_num
    · show (0 : ℚ) < (320/22253 : ℚ); norm_num
    · show (0 : ℚ) < (1264/129591 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (31616/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q29_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (320/22253 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q29_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (1264/129591 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q29_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4736/734349 : ℚ) ≤ (31616/734349 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((31616/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (4736/734349 : ℚ) ≤ (320/22253 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((320/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (4736/734349 : ℚ) ≤ (1264/129591 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1264/129591 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q29_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (117632/5140443 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q29) (γnew := (117632/5140443 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (31616/734349 : ℚ) else if p = 11 then (14464/467313 : ℚ) else (7936/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (31616/734349 : ℚ); norm_num
    · show (0 : ℚ) < (14464/467313 : ℚ); norm_num
    · show (0 : ℚ) < (7936/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (31616/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q29_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (14464/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q29_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (7936/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q29_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (117632/5140443 : ℚ) ≤ (31616/734349 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((31616/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (117632/5140443 : ℚ) ≤ (14464/467313 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((14464/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
    · show (117632/5140443 : ℚ) ≤ (7936/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((7936/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q29)); norm_num [w18delta_A1_7_11_17_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q29_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (117632/5140443 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q29_7_11_17 he

theorem w18capgap_A1_7_11_17_q29_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (4736/734349 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q29_3_11_17 he

theorem w18capgap_A1_7_11_17_q29_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (37888/3271191 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q29_3_7_17 he

theorem w18capgap_A1_7_11_17_q29_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q29 ∨ 1 - w18delta_A1_7_11_17_q29 + (14752/2116653 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q29_3_7_11 he

theorem w18win_A1_7_11_17_q29 {M' : ℕ} (hq : Nat.Prime 29) (hqM' : ¬29 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((29 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (29 : ℚ) * (M' : ℚ))
    (hE52 : ((29 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (29 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 29 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q29) (γf := (fun p => if p = 3 then (117632/5140443 : ℚ) else if p = 7 then (4736/734349 : ℚ) else if p = 11 then (37888/3271191 : ℚ) else (14752/2116653 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 0 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
  · intro p hp
    rw [← hsupp] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · rw [w18_I_formula hM'0, hsupp]
  · exact w18_Mprod_of_supp hM'0 hsupp
  · intro i hi
    rw [← hsupp] at hi
    exact (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd hM'0 (Nat.mem_primeFactors.mp hi).2.1
  · apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (117632/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (4736/734349 : ℚ); norm_num
    · show (0 : ℚ) < (37888/3271191 : ℚ); norm_num
    · show (0 : ℚ) < (14752/2116653 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q29_3 he
    · exact w18capgap_A1_7_11_17_q29_7 he
    · exact w18capgap_A1_7_11_17_q29_11 he
    · exact w18capgap_A1_7_11_17_q29_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q29_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q29_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q29_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,11,17}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,11,17}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_13_17_q29 : ℚ := (311/7735 : ℚ)
theorem w18LBgt_A1_7_13_17_q29_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q29 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q29]

theorem w18LBgt_A1_7_13_17_q29_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q29 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q29_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q29 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q29_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q29 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q29_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q29 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q29]

theorem w18LBle_A1_7_13_17_q29_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q29 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q29_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q29 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q29_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q29 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q29_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (662/208845 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_13_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q29_3 hv1 hv2) hv
  have hγ : (662/208845 : ℚ) = w18delta_A1_7_13_17_q29 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_13_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q29_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1072/54145 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q29_7 hv1 hv2) hv
  have hγ : (1072/54145 : ℚ) = w18delta_A1_7_13_17_q29 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q29_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (3448/100555 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q29_13 hv1 hv2) hv
  have hγ : (3448/100555 : ℚ) = w18delta_A1_7_13_17_q29 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q29_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (4832/131495 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q29) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q29_17 hv1 hv2) hv
  have hγ : (4832/131495 : ℚ) = w18delta_A1_7_13_17_q29 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q29]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q29_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (412/1137045 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q29) (γnew := (412/1137045 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1072/54145 : ℚ) else (662/208845 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1072/54145 : ℚ); norm_num
    · show (0 : ℚ) < (662/208845 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1072/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q29_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (662/208845 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (412/1137045 : ℚ) ≤ (1072/54145 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((1072/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (412/1137045 : ℚ) ≤ (662/208845 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((662/208845 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q29]
  · exact he

theorem w18gap_A1_7_13_17_q29_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (824/301665 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q29) (γnew := (824/301665 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3448/100555 : ℚ) else (662/208845 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3448/100555 : ℚ); norm_num
    · show (0 : ℚ) < (662/208845 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (3448/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q29_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (662/208845 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (824/301665 : ℚ) ≤ (3448/100555 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3448/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (824/301665 : ℚ) ≤ (662/208845 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((662/208845 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h3v,h13v] <;> norm_num [w18delta_A1_7_13_17_q29]
  · exact he

theorem w18gap_A1_7_13_17_q29_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (179488/60356205 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q29) (γnew := (179488/60356205 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4832/131495 : ℚ) else (662/208845 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4832/131495 : ℚ); norm_num
    · show (0 : ℚ) < (662/208845 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (4832/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q29_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (662/208845 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q29_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (179488/60356205 : ℚ) ≤ (4832/131495 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4832/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (179488/60356205 : ℚ) ≤ (662/208845 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((662/208845 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h17v] <;> norm_num [w18delta_A1_7_13_17_q29]
  · exact he

theorem w18gap_A1_7_13_17_q29_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1408/100555 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q29) (γnew := (1408/100555 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (3448/100555 : ℚ) else (1072/54145 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3448/100555 : ℚ); norm_num
    · show (0 : ℚ) < (1072/54145 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (3448/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q29_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1072/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1408/100555 : ℚ) ≤ (3448/100555 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3448/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (1408/100555 : ℚ) ≤ (1072/54145 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1072/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q29_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (15104/920465 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q29) (γnew := (15104/920465 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (4832/131495 : ℚ) else (1072/54145 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4832/131495 : ℚ); norm_num
    · show (0 : ℚ) < (1072/54145 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (4832/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q29_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1072/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q29_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (15104/920465 : ℚ) ≤ (4832/131495 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((4832/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (15104/920465 : ℚ) ≤ (1072/54145 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1072/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q29_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (52736/1709435 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q29) (γnew := (52736/1709435 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (4832/131495 : ℚ) else (3448/100555 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4832/131495 : ℚ); norm_num
    · show (0 : ℚ) < (3448/100555 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (4832/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q29_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (3448/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q29_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (52736/1709435 : ℚ) ≤ (4832/131495 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4832/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (52736/1709435 : ℚ) ≤ (3448/100555 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3448/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q29_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (3008/9150505 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q29) (γnew := (3008/9150505 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1408/100555 : ℚ) else if p = 7 then (824/301665 : ℚ) else (412/1137045 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1408/100555 : ℚ); norm_num
    · show (0 : ℚ) < (824/301665 : ℚ); norm_num
    · show (0 : ℚ) < (412/1137045 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1408/100555 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q29_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (824/301665 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q29_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (412/1137045 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q29_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3008/9150505 : ℚ) ≤ (1408/100555 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((1408/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (3008/9150505 : ℚ) ≤ (824/301665 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((824/301665 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (3008/9150505 : ℚ) ≤ (412/1137045 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((412/1137045 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rcases hc13 with h13v|h13v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q29]
  · exact he

theorem w18gap_A1_7_13_17_q29_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (54848/328606005 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q29) (γnew := (54848/328606005 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (15104/920465 : ℚ) else if p = 7 then (179488/60356205 : ℚ) else (412/1137045 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (15104/920465 : ℚ); norm_num
    · show (0 : ℚ) < (179488/60356205 : ℚ); norm_num
    · show (0 : ℚ) < (412/1137045 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (15104/920465 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q29_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (179488/60356205 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q29_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (412/1137045 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q29_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (54848/328606005 : ℚ) ≤ (15104/920465 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((15104/920465 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (54848/328606005 : ℚ) ≤ (179488/60356205 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((179488/60356205 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (54848/328606005 : ℚ) ≤ (412/1137045 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((412/1137045 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have hc17 : e' 17 = 1 ∨ e' 17 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rcases hc17 with h17v|h17v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q29]
  · exact he

theorem w18gap_A1_7_13_17_q29_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (221056/87181185 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q29) (γnew := (221056/87181185 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (52736/1709435 : ℚ) else if p = 13 then (179488/60356205 : ℚ) else (824/301665 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (52736/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (179488/60356205 : ℚ); norm_num
    · show (0 : ℚ) < (824/301665 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (52736/1709435 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q29_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (179488/60356205 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q29_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (824/301665 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q29_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (221056/87181185 : ℚ) ≤ (52736/1709435 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((52736/1709435 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (221056/87181185 : ℚ) ≤ (179488/60356205 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((179488/60356205 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (221056/87181185 : ℚ) ≤ (824/301665 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((824/301665 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q29]
  · exact he

theorem w18gap_A1_7_13_17_q29_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (18176/1709435 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q29) (γnew := (18176/1709435 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (52736/1709435 : ℚ) else if p = 13 then (15104/920465 : ℚ) else (1408/100555 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (52736/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (15104/920465 : ℚ); norm_num
    · show (0 : ℚ) < (1408/100555 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (52736/1709435 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q29_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (15104/920465 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q29_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (1408/100555 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q29_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q29_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (18176/1709435 : ℚ) ≤ (52736/1709435 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((52736/1709435 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (18176/1709435 : ℚ) ≤ (15104/920465 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((15104/920465 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
    · show (18176/1709435 : ℚ) ≤ (1408/100555 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1408/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q29)); norm_num [w18delta_A1_7_13_17_q29]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_13_17_q29_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (18176/1709435 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q29_7_13_17 he

theorem w18capgap_A1_7_13_17_q29_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (221056/87181185 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q29_3_13_17 he

theorem w18capgap_A1_7_13_17_q29_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (54848/328606005 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q29_3_7_17 he

theorem w18capgap_A1_7_13_17_q29_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q29 ∨ 1 - w18delta_A1_7_13_17_q29 + (3008/9150505 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q29_3_7_13 he

theorem w18win_A1_7_13_17_q29 {M' : ℕ} (hq : Nat.Prime 29) (hqM' : ¬29 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((29 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (29 : ℚ) * (M' : ℚ))
    (hE52 : ((29 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (29 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 29 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q29) (γf := (fun p => if p = 3 then (18176/1709435 : ℚ) else if p = 7 then (221056/87181185 : ℚ) else if p = 13 then (54848/328606005 : ℚ) else (3008/9150505 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 13 then 2 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
  · intro p hp
    rw [← hsupp] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · rw [w18_I_formula hM'0, hsupp]
  · exact w18_Mprod_of_supp hM'0 hsupp
  · intro i hi
    rw [← hsupp] at hi
    exact (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd hM'0 (Nat.mem_primeFactors.mp hi).2.1
  · apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q29]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (18176/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (221056/87181185 : ℚ); norm_num
    · show (0 : ℚ) < (54848/328606005 : ℚ); norm_num
    · show (0 : ℚ) < (3008/9150505 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q29_3 he
    · exact w18capgap_A1_7_13_17_q29_7 he
    · exact w18capgap_A1_7_13_17_q29_13 he
    · exact w18capgap_A1_7_13_17_q29_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q29_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q29_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q29_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q29_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,13,17}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,13,17}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_11_13_q31 : ℚ := (71/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q31_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q31 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q31]

theorem w18LBgt_A1_7_11_13_q31_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q31 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q31_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q31 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q31_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q31 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q31_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q31 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q31]

theorem w18LBle_A1_7_11_13_q31_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q31 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q31_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q31 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q31_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q31 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q31_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (916/27027 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q31_3 hv1 hv2) hv
  have hγ : (916/27027 : ℚ) = w18delta_A1_7_11_13_q31 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q31_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (354/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q31_7 hv1 hv2) hv
  have hγ : (354/7007 : ℚ) = w18delta_A1_7_11_13_q31 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q31_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (690/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q31_11 hv1 hv2) hv
  have hγ : (690/11011 : ℚ) = w18delta_A1_7_11_13_q31 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q31_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (846/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q31_13 hv1 hv2) hv
  have hγ : (846/13013 : ℚ) = w18delta_A1_7_11_13_q31 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q31_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (898/63063 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q31) (γnew := (898/63063 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (354/7007 : ℚ) else (916/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (354/7007 : ℚ); norm_num
    · show (0 : ℚ) < (916/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (354/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q31_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (916/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (898/63063 : ℚ) ≤ (354/7007 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((354/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (898/63063 : ℚ) ≤ (916/27027 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((916/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q31]
  · exact he

theorem w18gap_A1_7_11_13_q31_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (2570/99099 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q31) (γnew := (2570/99099 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (690/11011 : ℚ) else (916/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (690/11011 : ℚ); norm_num
    · show (0 : ℚ) < (916/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (690/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q31_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (916/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2570/99099 : ℚ) ≤ (690/11011 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((690/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (2570/99099 : ℚ) ≤ (916/27027 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((916/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (254/9009 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q31) (γnew := (254/9009 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (846/13013 : ℚ) else (916/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (846/13013 : ℚ); norm_num
    · show (0 : ℚ) < (916/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (846/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q31_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (916/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (254/9009 : ℚ) ≤ (846/13013 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((846/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (254/9009 : ℚ) ≤ (916/27027 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((916/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (3270/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q31) (γnew := (3270/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (690/11011 : ℚ) else (354/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (690/11011 : ℚ); norm_num
    · show (0 : ℚ) < (354/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (690/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q31_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (354/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3270/77077 : ℚ) ≤ (690/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((690/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (3270/77077 : ℚ) ≤ (354/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((354/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (582/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q31) (γnew := (582/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (846/13013 : ℚ) else (354/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (846/13013 : ℚ); norm_num
    · show (0 : ℚ) < (354/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (846/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q31_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (354/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (582/13013 : ℚ) ≤ (846/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((846/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (582/13013 : ℚ) ≤ (354/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((354/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (8130/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q31) (γnew := (8130/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (846/13013 : ℚ) else (690/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (846/13013 : ℚ); norm_num
    · show (0 : ℚ) < (690/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (846/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q31_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (690/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q31_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (8130/143143 : ℚ) ≤ (846/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((846/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (8130/143143 : ℚ) ≤ (690/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((690/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (1490/231231 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q31) (γnew := (1490/231231 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3270/77077 : ℚ) else if p = 7 then (2570/99099 : ℚ) else (898/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3270/77077 : ℚ); norm_num
    · show (0 : ℚ) < (2570/99099 : ℚ); norm_num
    · show (0 : ℚ) < (898/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (3270/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q31_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (2570/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q31_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (898/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q31_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1490/231231 : ℚ) ≤ (3270/77077 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3270/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (1490/231231 : ℚ) ≤ (2570/99099 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2570/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (1490/231231 : ℚ) ≤ (898/63063 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((898/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q31]
  · exact he

theorem w18gap_A1_7_11_13_q31_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (2/231 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q31) (γnew := (2/231 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (582/13013 : ℚ) else if p = 7 then (254/9009 : ℚ) else (898/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (582/13013 : ℚ); norm_num
    · show (0 : ℚ) < (254/9009 : ℚ); norm_num
    · show (0 : ℚ) < (898/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (582/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q31_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (254/9009 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q31_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (898/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q31_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2/231 : ℚ) ≤ (582/13013 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((582/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (2/231 : ℚ) ≤ (254/9009 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((254/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (2/231 : ℚ) ≤ (898/63063 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((898/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (670/33033 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q31) (γnew := (670/33033 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (8130/143143 : ℚ) else if p = 11 then (254/9009 : ℚ) else (2570/99099 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (8130/143143 : ℚ); norm_num
    · show (0 : ℚ) < (254/9009 : ℚ); norm_num
    · show (0 : ℚ) < (2570/99099 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (8130/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q31_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (254/9009 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q31_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (2570/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q31_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (670/33033 : ℚ) ≤ (8130/143143 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((8130/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (670/33033 : ℚ) ≤ (254/9009 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((254/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (670/33033 : ℚ) ≤ (2570/99099 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2570/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q31_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (750/20449 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q31) (γnew := (750/20449 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (8130/143143 : ℚ) else if p = 11 then (582/13013 : ℚ) else (3270/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (8130/143143 : ℚ); norm_num
    · show (0 : ℚ) < (582/13013 : ℚ); norm_num
    · show (0 : ℚ) < (3270/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (8130/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q31_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (582/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q31_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (3270/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q31_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (750/20449 : ℚ) ≤ (8130/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((8130/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (750/20449 : ℚ) ≤ (582/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((582/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
    · show (750/20449 : ℚ) ≤ (3270/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((3270/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q31)); norm_num [w18delta_A1_7_11_13_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q31_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (750/20449 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q31_7_11_13 he

theorem w18capgap_A1_7_11_13_q31_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (670/33033 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q31_3_11_13 he

theorem w18capgap_A1_7_11_13_q31_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (2/231 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q31_3_7_13 he

theorem w18capgap_A1_7_11_13_q31_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q31 ∨ 1 - w18delta_A1_7_11_13_q31 + (1490/231231 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q31_3_7_11 he

theorem w18win_A1_7_11_13_q31 {M' : ℕ} (hq : Nat.Prime 31) (hqM' : ¬31 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((31 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (31 : ℚ) * (M' : ℚ))
    (hE52 : ((31 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (31 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 31 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q31) (γf := (fun p => if p = 3 then (750/20449 : ℚ) else if p = 7 then (670/33033 : ℚ) else if p = 11 then (2/231 : ℚ) else (1490/231231 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 0 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
  · intro p hp
    rw [← hsupp] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · rw [w18_I_formula hM'0, hsupp]
  · exact w18_Mprod_of_supp hM'0 hsupp
  · intro i hi
    rw [← hsupp] at hi
    exact (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd hM'0 (Nat.mem_primeFactors.mp hi).2.1
  · apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (750/20449 : ℚ); norm_num
    · show (0 : ℚ) < (670/33033 : ℚ); norm_num
    · show (0 : ℚ) < (2/231 : ℚ); norm_num
    · show (0 : ℚ) < (1490/231231 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q31_3 he
    · exact w18capgap_A1_7_11_13_q31_7 he
    · exact w18capgap_A1_7_11_13_q31_11 he
    · exact w18capgap_A1_7_11_13_q31_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q31_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q31_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q31_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,11,13}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,11,13}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_11_17_q31 : ℚ := (69/1309 : ℚ)
theorem w18LBgt_A1_7_11_17_q31_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q31 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q31]

theorem w18LBgt_A1_7_11_17_q31_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q31 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q31_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q31 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q31_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q31 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q31_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q31 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q31]

theorem w18LBle_A1_7_11_17_q31_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q31 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q31_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q31 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q31_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q31 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q31_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (554/35343 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q31_3 hv1 hv2) hv
  have hγ : (554/35343 : ℚ) = w18delta_A1_7_11_17_q31 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q31_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (296/9163 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q31_7 hv1 hv2) hv
  have hγ : (296/9163 : ℚ) = w18delta_A1_7_11_17_q31 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q31_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (640/14399 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q31_11 hv1 hv2) hv
  have hγ : (640/14399 : ℚ) = w18delta_A1_7_11_17_q31 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q31_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1096/22253 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q31_17 hv1 hv2) hv
  have hγ : (1096/22253 : ℚ) = w18delta_A1_7_11_17_q31 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q31_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (2476/192423 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q31) (γnew := (2476/192423 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (296/9163 : ℚ) else (554/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (296/9163 : ℚ); norm_num
    · show (0 : ℚ) < (554/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (296/9163 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q31_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (554/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2476/192423 : ℚ) ≤ (296/9163 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((296/9163 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (2476/192423 : ℚ) ≤ (554/35343 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((554/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q31]
  · exact he

theorem w18gap_A1_7_11_17_q31_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1000/129591 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q31) (γnew := (1000/129591 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (640/14399 : ℚ) else (554/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (640/14399 : ℚ); norm_num
    · show (0 : ℚ) < (554/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (640/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q31_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (554/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1000/129591 : ℚ) ≤ (640/14399 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((640/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (1000/129591 : ℚ) ≤ (554/35343 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((554/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q31]
  · exact he

theorem w18gap_A1_7_11_17_q31_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (824/66759 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q31) (γnew := (824/66759 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1096/22253 : ℚ) else (554/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1096/22253 : ℚ); norm_num
    · show (0 : ℚ) < (554/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1096/22253 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q31_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (554/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (824/66759 : ℚ) ≤ (1096/22253 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1096/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (824/66759 : ℚ) ≤ (554/35343 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((554/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q31_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (2440/100793 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q31) (γnew := (2440/100793 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (640/14399 : ℚ) else (296/9163 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (640/14399 : ℚ); norm_num
    · show (0 : ℚ) < (296/9163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (640/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q31_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (296/9163 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2440/100793 : ℚ) ≤ (640/14399 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((640/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (2440/100793 : ℚ) ≤ (296/9163 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((296/9163 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q31_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (4504/155771 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q31) (γnew := (4504/155771 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1096/22253 : ℚ) else (296/9163 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1096/22253 : ℚ); norm_num
    · show (0 : ℚ) < (296/9163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1096/22253 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q31_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (296/9163 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4504/155771 : ℚ) ≤ (1096/22253 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((1096/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (4504/155771 : ℚ) ≤ (296/9163 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((296/9163 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q31_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (10040/244783 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q31) (γnew := (10040/244783 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (1096/22253 : ℚ) else (640/14399 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1096/22253 : ℚ); norm_num
    · show (0 : ℚ) < (640/14399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1096/22253 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q31_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (640/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q31_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10040/244783 : ℚ) ≤ (1096/22253 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1096/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (10040/244783 : ℚ) ≤ (640/14399 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((640/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q31_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (3480/705551 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q31) (γnew := (3480/705551 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2440/100793 : ℚ) else if p = 7 then (1000/129591 : ℚ) else (2476/192423 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2440/100793 : ℚ); norm_num
    · show (0 : ℚ) < (1000/129591 : ℚ); norm_num
    · show (0 : ℚ) < (2476/192423 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (2440/100793 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q31_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1000/129591 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q31_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (2476/192423 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q31_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3480/705551 : ℚ) ≤ (2440/100793 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2440/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (3480/705551 : ℚ) ≤ (1000/129591 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1000/129591 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (3480/705551 : ℚ) ≤ (2476/192423 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2476/192423 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q31]
  · exact he

theorem w18gap_A1_7_11_17_q31_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (10408/1090397 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q31) (γnew := (10408/1090397 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4504/155771 : ℚ) else if p = 7 then (824/66759 : ℚ) else (2476/192423 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (4504/155771 : ℚ); norm_num
    · show (0 : ℚ) < (824/66759 : ℚ); norm_num
    · show (0 : ℚ) < (2476/192423 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (4504/155771 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q31_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (824/66759 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q31_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (2476/192423 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q31_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10408/1090397 : ℚ) ≤ (4504/155771 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4504/155771 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (10408/1090397 : ℚ) ≤ (824/66759 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((824/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (10408/1090397 : ℚ) ≤ (2476/192423 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2476/192423 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q31_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1080/244783 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q31) (γnew := (1080/244783 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10040/244783 : ℚ) else if p = 11 then (824/66759 : ℚ) else (1000/129591 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (10040/244783 : ℚ); norm_num
    · show (0 : ℚ) < (824/66759 : ℚ); norm_num
    · show (0 : ℚ) < (1000/129591 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (10040/244783 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q31_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (824/66759 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q31_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1000/129591 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q31_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1080/244783 : ℚ) ≤ (10040/244783 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((10040/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (1080/244783 : ℚ) ≤ (824/66759 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((824/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (1080/244783 : ℚ) ≤ (1000/129591 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1000/129591 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q31_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (35720/1713481 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q31) (γnew := (35720/1713481 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (10040/244783 : ℚ) else if p = 11 then (4504/155771 : ℚ) else (2440/100793 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (10040/244783 : ℚ); norm_num
    · show (0 : ℚ) < (4504/155771 : ℚ); norm_num
    · show (0 : ℚ) < (2440/100793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (10040/244783 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q31_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (4504/155771 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q31_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (2440/100793 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q31_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (35720/1713481 : ℚ) ≤ (10040/244783 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((10040/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (35720/1713481 : ℚ) ≤ (4504/155771 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4504/155771 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
    · show (35720/1713481 : ℚ) ≤ (2440/100793 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2440/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q31)); norm_num [w18delta_A1_7_11_17_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q31_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (35720/1713481 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q31_7_11_17 he

theorem w18capgap_A1_7_11_17_q31_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (1080/244783 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q31_3_11_17 he

theorem w18capgap_A1_7_11_17_q31_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (10408/1090397 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q31_3_7_17 he

theorem w18capgap_A1_7_11_17_q31_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q31 ∨ 1 - w18delta_A1_7_11_17_q31 + (3480/705551 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q31_3_7_11 he

theorem w18win_A1_7_11_17_q31 {M' : ℕ} (hq : Nat.Prime 31) (hqM' : ¬31 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((31 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (31 : ℚ) * (M' : ℚ))
    (hE52 : ((31 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (31 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 31 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q31) (γf := (fun p => if p = 3 then (35720/1713481 : ℚ) else if p = 7 then (1080/244783 : ℚ) else if p = 11 then (10408/1090397 : ℚ) else (3480/705551 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 0 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
  · intro p hp
    rw [← hsupp] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · rw [w18_I_formula hM'0, hsupp]
  · exact w18_Mprod_of_supp hM'0 hsupp
  · intro i hi
    rw [← hsupp] at hi
    exact (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd hM'0 (Nat.mem_primeFactors.mp hi).2.1
  · apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (35720/1713481 : ℚ); norm_num
    · show (0 : ℚ) < (1080/244783 : ℚ); norm_num
    · show (0 : ℚ) < (10408/1090397 : ℚ); norm_num
    · show (0 : ℚ) < (3480/705551 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q31_3 he
    · exact w18capgap_A1_7_11_17_q31_7 he
    · exact w18capgap_A1_7_11_17_q31_11 he
    · exact w18capgap_A1_7_11_17_q31_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q31_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q31_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q31_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,11,17}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,11,17}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_13_17_q31 : ℚ := (59/1547 : ℚ)
theorem w18LBgt_A1_7_13_17_q31_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q31 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q31]

theorem w18LBgt_A1_7_13_17_q31_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q31 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q31_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q31 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q31_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q31 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q31_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q31 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q31]

theorem w18LBle_A1_7_13_17_q31_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q31 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q31_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q31 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q31_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q31 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q31_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (46/41769 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_13_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q31_3 hv1 hv2) hv
  have hγ : (46/41769 : ℚ) = w18delta_A1_7_13_17_q31 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_13_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q31_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (192/10829 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q31_7 hv1 hv2) hv
  have hγ : (192/10829 : ℚ) = w18delta_A1_7_13_17_q31 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q31_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (648/20111 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q31_13 hv1 hv2) hv
  have hγ : (648/20111 : ℚ) = w18delta_A1_7_13_17_q31 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q31_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (912/26299 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q31) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q31_17 hv1 hv2) hv
  have hγ : (912/26299 : ℚ) = w18delta_A1_7_13_17_q31 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q31]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q31_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (3344/4775589 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q31) (γnew := (3344/4775589 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (192/10829 : ℚ) else (46/41769 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (192/10829 : ℚ); norm_num
    · show (0 : ℚ) < (46/41769 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (192/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q31_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (46/41769 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3344/4775589 : ℚ) ≤ (192/10829 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((192/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (3344/4775589 : ℚ) ≤ (46/41769 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((46/41769 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q31]
  · exact he

theorem w18gap_A1_7_13_17_q31_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (40/60333 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q31) (γnew := (40/60333 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (648/20111 : ℚ) else (46/41769 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (648/20111 : ℚ); norm_num
    · show (0 : ℚ) < (46/41769 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (648/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q31_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (46/41769 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (40/60333 : ℚ) ≤ (648/20111 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((648/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (40/60333 : ℚ) ≤ (46/41769 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((46/41769 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h3v,h13v] <;> norm_num [w18delta_A1_7_13_17_q31]
  · exact he

theorem w18gap_A1_7_13_17_q31_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (10928/12071241 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q31) (γnew := (10928/12071241 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (912/26299 : ℚ) else (46/41769 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (912/26299 : ℚ); norm_num
    · show (0 : ℚ) < (46/41769 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (912/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q31_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (46/41769 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q31_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10928/12071241 : ℚ) ≤ (912/26299 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((912/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (10928/12071241 : ℚ) ≤ (46/41769 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((46/41769 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h17v] <;> norm_num [w18delta_A1_7_13_17_q31]
  · exact he

theorem w18gap_A1_7_13_17_q31_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (240/20111 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q31) (γnew := (240/20111 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (648/20111 : ℚ) else (192/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (648/20111 : ℚ); norm_num
    · show (0 : ℚ) < (192/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (648/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q31_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (192/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (240/20111 : ℚ) ≤ (648/20111 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((648/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (240/20111 : ℚ) ≤ (192/10829 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((192/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q31_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (2640/184093 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q31) (γnew := (2640/184093 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (912/26299 : ℚ) else (192/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (912/26299 : ℚ); norm_num
    · show (0 : ℚ) < (192/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (912/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q31_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (192/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q31_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2640/184093 : ℚ) ≤ (912/26299 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((912/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (2640/184093 : ℚ) ≤ (192/10829 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((192/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q31_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (9840/341887 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q31) (γnew := (9840/341887 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (912/26299 : ℚ) else (648/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (912/26299 : ℚ); norm_num
    · show (0 : ℚ) < (648/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (912/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q31_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (648/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q31_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (9840/341887 : ℚ) ≤ (912/26299 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((912/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (9840/341887 : ℚ) ≤ (648/20111 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((648/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q31_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (1808/6898073 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q31) (γnew := (1808/6898073 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (240/20111 : ℚ) else if p = 7 then (40/60333 : ℚ) else (3344/4775589 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (240/20111 : ℚ); norm_num
    · show (0 : ℚ) < (40/60333 : ℚ); norm_num
    · show (0 : ℚ) < (3344/4775589 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (240/20111 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q31_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (40/60333 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q31_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (3344/4775589 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q31_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1808/6898073 : ℚ) ≤ (240/20111 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((240/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (1808/6898073 : ℚ) ≤ (40/60333 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((40/60333 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (1808/6898073 : ℚ) ≤ (3344/4775589 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((3344/4775589 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 ∨ e' 7 = 3 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v|h7v <;> rcases hc13 with h13v|h13v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q31]
  · exact he

theorem w18gap_A1_7_13_17_q31_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (696016/1380145221 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q31) (γnew := (696016/1380145221 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2640/184093 : ℚ) else if p = 7 then (10928/12071241 : ℚ) else (3344/4775589 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2640/184093 : ℚ); norm_num
    · show (0 : ℚ) < (10928/12071241 : ℚ); norm_num
    · show (0 : ℚ) < (3344/4775589 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (2640/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q31_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (10928/12071241 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q31_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (3344/4775589 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q31_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (696016/1380145221 : ℚ) ≤ (2640/184093 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((2640/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (696016/1380145221 : ℚ) ≤ (10928/12071241 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((10928/12071241 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (696016/1380145221 : ℚ) ≤ (3344/4775589 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((3344/4775589 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q31]
  · exact he

theorem w18gap_A1_7_13_17_q31_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (8144/17436237 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q31) (γnew := (8144/17436237 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (9840/341887 : ℚ) else if p = 13 then (10928/12071241 : ℚ) else (40/60333 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (9840/341887 : ℚ); norm_num
    · show (0 : ℚ) < (10928/12071241 : ℚ); norm_num
    · show (0 : ℚ) < (40/60333 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (9840/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q31_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (10928/12071241 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q31_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (40/60333 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q31_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (8144/17436237 : ℚ) ≤ (9840/341887 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((9840/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (8144/17436237 : ℚ) ≤ (10928/12071241 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((10928/12071241 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (8144/17436237 : ℚ) ≤ (40/60333 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((40/60333 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q31]
  · exact he

theorem w18gap_A1_7_13_17_q31_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (2928/341887 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q31) (γnew := (2928/341887 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (9840/341887 : ℚ) else if p = 13 then (2640/184093 : ℚ) else (240/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (9840/341887 : ℚ); norm_num
    · show (0 : ℚ) < (2640/184093 : ℚ); norm_num
    · show (0 : ℚ) < (240/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (9840/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q31_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (2640/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q31_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (240/20111 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q31_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q31_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2928/341887 : ℚ) ≤ (9840/341887 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((9840/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (2928/341887 : ℚ) ≤ (2640/184093 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2640/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
    · show (2928/341887 : ℚ) ≤ (240/20111 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((240/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q31)); norm_num [w18delta_A1_7_13_17_q31]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_13_17_q31_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (2928/341887 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q31_7_13_17 he

theorem w18capgap_A1_7_13_17_q31_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (8144/17436237 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q31_3_13_17 he

theorem w18capgap_A1_7_13_17_q31_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (696016/1380145221 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q31_3_7_17 he

theorem w18capgap_A1_7_13_17_q31_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q31 ∨ 1 - w18delta_A1_7_13_17_q31 + (1808/6898073 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q31_3_7_13 he

theorem w18win_A1_7_13_17_q31 {M' : ℕ} (hq : Nat.Prime 31) (hqM' : ¬31 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((31 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (31 : ℚ) * (M' : ℚ))
    (hE52 : ((31 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (31 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 31 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q31) (γf := (fun p => if p = 3 then (2928/341887 : ℚ) else if p = 7 then (8144/17436237 : ℚ) else if p = 13 then (696016/1380145221 : ℚ) else (1808/6898073 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
  · intro p hp
    rw [← hsupp] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · rw [w18_I_formula hM'0, hsupp]
  · exact w18_Mprod_of_supp hM'0 hsupp
  · intro i hi
    rw [← hsupp] at hi
    exact (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd hM'0 (Nat.mem_primeFactors.mp hi).2.1
  · apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q31]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (2928/341887 : ℚ); norm_num
    · show (0 : ℚ) < (8144/17436237 : ℚ); norm_num
    · show (0 : ℚ) < (696016/1380145221 : ℚ); norm_num
    · show (0 : ℚ) < (1808/6898073 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q31_3 he
    · exact w18capgap_A1_7_13_17_q31_7 he
    · exact w18capgap_A1_7_13_17_q31_13 he
    · exact w18capgap_A1_7_13_17_q31_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q31_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q31_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q31_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q31_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,13,17}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,13,17}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

set_option maxHeartbeats 6400000 in
theorem w18_windowQ_betaA_q29_31 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) → (77 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    q ∈ ([29,31] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
    2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (77 : ℤ) ≤ slack (M * q) D := by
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
  have hE52 : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ 52 := by
    have h1 : (sigma D : ℚ) ≤ ((2 * D + 52 : ℕ) : ℚ) := by exact_mod_cast hle
    rw [hσD, hDeq] at h1
    push_cast at h1
    linarith [h1]
  have hbig : 100000000 < q * D' := by rw [← hDeq]; exact hgt
  have hv3le : D'.factorization 3 ≤ 1 := by
    have hle3 := (Nat.factorization_le_iff_dvd hD'0 hMne).mpr hD'M 3
    obtain ⟨hv3, -, -, -, -, -, -, -⟩ := w12_betaA_exps hβ
    omega
  have hsuppSub : ∀ p ∈ D'.primeFactors, p ∈ ({3,7,11,13,17} : Finset ℕ) := by
    intro p hp
    have h2 := Nat.primeFactors_mono hD'M hMne hp
    rwa [w12_primeFactors_betaA hMne hModd hpmax hβ] at h2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqmem
  rcases hqmem with rfl|rfl
  · -- q = 29
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (29 : ℚ) / ((29 : ℚ) + 1)
    · exact False.elim (w18_window_false_of_thr hq hD'0 hthr hE0)
    · by_cases h3 : 3 ∣ D' <;> by_cases h7 : 7 ∣ D' <;> by_cases h11 : 11 ∣ D' <;> by_cases h13 : 13 ∣ D' <;> by_cases h17 : 17 ∣ D'
      · have hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ) := by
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
      · have hsupp : D'.primeFactors = ({3,7,11,13} : Finset ℕ) := by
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
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_A1_7_11_13_q29 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
      · have hsupp : D'.primeFactors = ({3,7,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_A1_7_11_17_q29 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
      · have hsupp : D'.primeFactors = ({3,7,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,7,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_A1_7_13_17_q29 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
      · have hsupp : D'.primeFactors = ({3,7,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,7,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,7} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · simp
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,11,13,17} : Finset ℕ) := by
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
      · have hsupp : D'.primeFactors = ({7,11,13} : Finset ℕ) := by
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
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · simp
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · intro h
            exact (Finset.notMem_empty p h).elim
        rw [hsupp] at hthr
        simp only [Finset.prod_empty] at hthr
        norm_num at hthr
  · -- q = 31
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (31 : ℚ) / ((31 : ℚ) + 1)
    · exact False.elim (w18_window_false_of_thr hq hD'0 hthr hE0)
    · by_cases h3 : 3 ∣ D' <;> by_cases h7 : 7 ∣ D' <;> by_cases h11 : 11 ∣ D' <;> by_cases h13 : 13 ∣ D' <;> by_cases h17 : 17 ∣ D'
      · have hsupp : D'.primeFactors = ({3,7,11,13,17} : Finset ℕ) := by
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
        exact hgr M 31 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,7,11,13} : Finset ℕ) := by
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
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_A1_7_11_13_q31 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
      · have hsupp : D'.primeFactors = ({3,7,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_A1_7_11_17_q31 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
      · have hsupp : D'.primeFactors = ({3,7,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,7,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_A1_7_13_17_q31 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
      · have hsupp : D'.primeFactors = ({3,7,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,7,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,7} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · simp
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,11,13,17} : Finset ℕ) := by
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
      · have hsupp : D'.primeFactors = ({7,11,13} : Finset ℕ) := by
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
            · exact absurd hpdvd h17
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({7} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · simp
            · simp
            · exact absurd hpdvd h17
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · simp
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({13,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({13} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h17
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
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
            · exact absurd hpdvd h7
            · exact absurd hpdvd h11
            · exact absurd hpdvd h13
            · exact absurd hpdvd h17
          · intro h
            exact (Finset.notMem_empty p h).elim
        rw [hsupp] at hthr
        simp only [Finset.prod_empty] at hthr
        norm_num at hthr

end Erdos470