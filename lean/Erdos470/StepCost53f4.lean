import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaA_q37_41)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualA_f4` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualA_f4 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) →
      (77 : ℤ) ≤ slack (M * q) D


def w18delta_A1_7_11_13_q37 : ℚ := (1259/19019 : ℚ)
theorem w18LBgt_A1_7_11_13_q37_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q37 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q37]

theorem w18LBgt_A1_7_11_13_q37_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q37 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q37_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q37 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q37_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q37 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q37_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q37 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q37]

theorem w18LBle_A1_7_11_13_q37_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q37 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q37_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q37 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q37_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q37 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q37_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14974/513513 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q37_3 hv1 hv2) hv
  have hγ : (14974/513513 : ℚ) = w18delta_A1_7_11_13_q37 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q37_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (6096/133133 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q37_7 hv1 hv2) hv
  have hγ : (6096/133133 : ℚ) = w18delta_A1_7_11_13_q37 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q37_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (12120/209209 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q37_11 hv1 hv2) hv
  have hγ : (12120/209209 : ℚ) = w18delta_A1_7_11_13_q37 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q37_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14904/247247 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q37_13 hv1 hv2) hv
  have hγ : (14904/247247 : ℚ) = w18delta_A1_7_11_13_q37 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q37_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (11392/1198197 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q37) (γnew := (11392/1198197 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6096/133133 : ℚ) else (14974/513513 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6096/133133 : ℚ); norm_num
    · show (0 : ℚ) < (14974/513513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (6096/133133 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q37_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14974/513513 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (11392/1198197 : ℚ) ≤ (6096/133133 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((6096/133133 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (11392/1198197 : ℚ) ≤ (14974/513513 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((14974/513513 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q37]
  · exact he

theorem w18gap_A1_7_11_13_q37_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (39920/1882881 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q37) (γnew := (39920/1882881 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (12120/209209 : ℚ) else (14974/513513 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (12120/209209 : ℚ); norm_num
    · show (0 : ℚ) < (14974/513513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (12120/209209 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q37_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14974/513513 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (39920/1882881 : ℚ) ≤ (12120/209209 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((12120/209209 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (39920/1882881 : ℚ) ≤ (14974/513513 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((14974/513513 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q37_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (4016/171171 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q37) (γnew := (4016/171171 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (14904/247247 : ℚ) else (14974/513513 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14904/247247 : ℚ); norm_num
    · show (0 : ℚ) < (14974/513513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14904/247247 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q37_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14974/513513 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4016/171171 : ℚ) ≤ (14904/247247 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((14904/247247 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (4016/171171 : ℚ) ≤ (14974/513513 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((14974/513513 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q37_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (55200/1464463 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q37) (γnew := (55200/1464463 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (12120/209209 : ℚ) else (6096/133133 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (12120/209209 : ℚ); norm_num
    · show (0 : ℚ) < (6096/133133 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (12120/209209 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q37_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (6096/133133 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (55200/1464463 : ℚ) ≤ (12120/209209 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((12120/209209 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (55200/1464463 : ℚ) ≤ (6096/133133 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((6096/133133 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q37_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (9888/247247 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q37) (γnew := (9888/247247 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (14904/247247 : ℚ) else (6096/133133 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14904/247247 : ℚ); norm_num
    · show (0 : ℚ) < (6096/133133 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14904/247247 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q37_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (6096/133133 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (9888/247247 : ℚ) ≤ (14904/247247 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((14904/247247 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (9888/247247 : ℚ) ≤ (6096/133133 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((6096/133133 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q37_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (141600/2719717 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q37) (γnew := (141600/2719717 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (14904/247247 : ℚ) else (12120/209209 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14904/247247 : ℚ); norm_num
    · show (0 : ℚ) < (12120/209209 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (14904/247247 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q37_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (12120/209209 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q37_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (141600/2719717 : ℚ) ≤ (14904/247247 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((14904/247247 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (141600/2719717 : ℚ) ≤ (12120/209209 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((12120/209209 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q37_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (7520/4393389 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q37) (γnew := (7520/4393389 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (55200/1464463 : ℚ) else if p = 7 then (39920/1882881 : ℚ) else (11392/1198197 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (55200/1464463 : ℚ); norm_num
    · show (0 : ℚ) < (39920/1882881 : ℚ); norm_num
    · show (0 : ℚ) < (11392/1198197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (55200/1464463 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q37_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (39920/1882881 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q37_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (11392/1198197 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q37_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (7520/4393389 : ℚ) ≤ (55200/1464463 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((55200/1464463 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (7520/4393389 : ℚ) ≤ (39920/1882881 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((39920/1882881 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (7520/4393389 : ℚ) ≤ (11392/1198197 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((11392/1198197 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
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
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q37]
  · exact he

theorem w18gap_A1_7_11_13_q37_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (32/8151 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q37) (γnew := (32/8151 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (9888/247247 : ℚ) else if p = 7 then (4016/171171 : ℚ) else (11392/1198197 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (9888/247247 : ℚ); norm_num
    · show (0 : ℚ) < (4016/171171 : ℚ); norm_num
    · show (0 : ℚ) < (11392/1198197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (9888/247247 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q37_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (4016/171171 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q37_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (11392/1198197 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q37_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (32/8151 : ℚ) ≤ (9888/247247 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((9888/247247 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (32/8151 : ℚ) ≤ (4016/171171 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((4016/171171 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (32/8151 : ℚ) ≤ (11392/1198197 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((11392/1198197 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_11_13_q37]
  · exact he

theorem w18gap_A1_7_11_13_q37_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (9760/627627 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q37) (γnew := (9760/627627 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (141600/2719717 : ℚ) else if p = 11 then (4016/171171 : ℚ) else (39920/1882881 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (141600/2719717 : ℚ); norm_num
    · show (0 : ℚ) < (4016/171171 : ℚ); norm_num
    · show (0 : ℚ) < (39920/1882881 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (141600/2719717 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q37_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (4016/171171 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q37_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (39920/1882881 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q37_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (9760/627627 : ℚ) ≤ (141600/2719717 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((141600/2719717 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (9760/627627 : ℚ) ≤ (4016/171171 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4016/171171 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (9760/627627 : ℚ) ≤ (39920/1882881 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((39920/1882881 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q37_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (86880/2719717 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q37) (γnew := (86880/2719717 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (141600/2719717 : ℚ) else if p = 11 then (9888/247247 : ℚ) else (55200/1464463 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (141600/2719717 : ℚ); norm_num
    · show (0 : ℚ) < (9888/247247 : ℚ); norm_num
    · show (0 : ℚ) < (55200/1464463 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (141600/2719717 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q37_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (9888/247247 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q37_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (55200/1464463 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q37_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (86880/2719717 : ℚ) ≤ (141600/2719717 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((141600/2719717 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (86880/2719717 : ℚ) ≤ (9888/247247 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((9888/247247 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
    · show (86880/2719717 : ℚ) ≤ (55200/1464463 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((55200/1464463 : ℚ) + (1 - w18delta_A1_7_11_13_q37)); norm_num [w18delta_A1_7_11_13_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q37_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (86880/2719717 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q37_7_11_13 he

theorem w18capgap_A1_7_11_13_q37_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (9760/627627 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q37_3_11_13 he

theorem w18capgap_A1_7_11_13_q37_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (32/8151 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q37_3_7_13 he

theorem w18capgap_A1_7_11_13_q37_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q37 ∨ 1 - w18delta_A1_7_11_13_q37 + (7520/4393389 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q37_3_7_11 he

theorem w18win_A1_7_11_13_q37 {M' : ℕ} (hq : Nat.Prime 37) (hqM' : ¬37 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((37 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (37 : ℚ) * (M' : ℚ))
    (hE52 : ((37 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (37 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 37 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q37) (γf := (fun p => if p = 3 then (86880/2719717 : ℚ) else if p = 7 then (9760/627627 : ℚ) else if p = 11 then (32/8151 : ℚ) else (7520/4393389 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (86880/2719717 : ℚ); norm_num
    · show (0 : ℚ) < (9760/627627 : ℚ); norm_num
    · show (0 : ℚ) < (32/8151 : ℚ); norm_num
    · show (0 : ℚ) < (7520/4393389 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q37_3 he
    · exact w18capgap_A1_7_11_13_q37_7 he
    · exact w18capgap_A1_7_11_13_q37_11 he
    · exact w18capgap_A1_7_11_13_q37_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q37_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q37_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q37_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q37_13 hv1 hv2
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

def w18delta_A1_7_11_17_q37 : ℚ := (1191/24871 : ℚ)
theorem w18LBgt_A1_7_11_17_q37_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q37 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q37]

theorem w18LBgt_A1_7_11_17_q37_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q37 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q37_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q37 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q37_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q37 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q37_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q37 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q37]

theorem w18LBle_A1_7_11_17_q37_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q37 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q37_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q37 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q37_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q37 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q37_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7286/671517 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q37_3 hv1 hv2) hv
  have hγ : (7286/671517 : ℚ) = w18delta_A1_7_11_17_q37 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q37_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (4784/174097 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q37_7 hv1 hv2) hv
  have hγ : (4784/174097 : ℚ) = w18delta_A1_7_11_17_q37 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q37_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (10840/273581 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q37_11 hv1 hv2) hv
  have hγ : (10840/273581 : ℚ) = w18delta_A1_7_11_17_q37 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q37_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (18784/422807 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q37_17 hv1 hv2) hv
  have hγ : (18784/422807 : ℚ) = w18delta_A1_7_11_17_q37 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q37_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (29404/3656037 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q37) (γnew := (29404/3656037 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4784/174097 : ℚ) else (7286/671517 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4784/174097 : ℚ); norm_num
    · show (0 : ℚ) < (7286/671517 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (4784/174097 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q37_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7286/671517 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (29404/3656037 : ℚ) ≤ (4784/174097 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4784/174097 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (29404/3656037 : ℚ) ≤ (7286/671517 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((7286/671517 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q37]
  · exact he

theorem w18gap_A1_7_11_17_q37_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7120/2462229 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q37) (γnew := (7120/2462229 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10840/273581 : ℚ) else (7286/671517 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10840/273581 : ℚ); norm_num
    · show (0 : ℚ) < (7286/671517 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (10840/273581 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q37_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7286/671517 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (7120/2462229 : ℚ) ≤ (10840/273581 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((10840/273581 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (7120/2462229 : ℚ) ≤ (7286/671517 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((7286/671517 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q37]
  · exact he

theorem w18gap_A1_7_11_17_q37_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (9536/1268421 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q37) (γnew := (9536/1268421 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (18784/422807 : ℚ) else (7286/671517 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (18784/422807 : ℚ); norm_num
    · show (0 : ℚ) < (7286/671517 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (18784/422807 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q37_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7286/671517 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (9536/1268421 : ℚ) ≤ (18784/422807 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((18784/422807 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (9536/1268421 : ℚ) ≤ (7286/671517 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((7286/671517 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q37_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (37120/1915067 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q37) (γnew := (37120/1915067 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (10840/273581 : ℚ) else (4784/174097 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10840/273581 : ℚ); norm_num
    · show (0 : ℚ) < (4784/174097 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (10840/273581 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q37_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (4784/174097 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (37120/1915067 : ℚ) ≤ (10840/273581 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((10840/273581 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (37120/1915067 : ℚ) ≤ (4784/174097 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4784/174097 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q37_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (71296/2959649 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q37) (γnew := (71296/2959649 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (18784/422807 : ℚ) else (4784/174097 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (18784/422807 : ℚ); norm_num
    · show (0 : ℚ) < (4784/174097 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (18784/422807 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q37_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (4784/174097 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (71296/2959649 : ℚ) ≤ (18784/422807 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((18784/422807 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (71296/2959649 : ℚ) ≤ (4784/174097 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4784/174097 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q37_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (168320/4650877 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q37) (γnew := (168320/4650877 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (18784/422807 : ℚ) else (10840/273581 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (18784/422807 : ℚ); norm_num
    · show (0 : ℚ) < (10840/273581 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (18784/422807 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q37_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (10840/273581 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q37_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (168320/4650877 : ℚ) ≤ (18784/422807 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((18784/422807 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (168320/4650877 : ℚ) ≤ (10840/273581 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((10840/273581 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q37_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (1440/13405469 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q37) (γnew := (1440/13405469 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (37120/1915067 : ℚ) else if p = 7 then (7120/2462229 : ℚ) else (29404/3656037 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (37120/1915067 : ℚ); norm_num
    · show (0 : ℚ) < (7120/2462229 : ℚ); norm_num
    · show (0 : ℚ) < (29404/3656037 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (37120/1915067 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q37_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7120/2462229 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q37_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (29404/3656037 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q37_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1440/13405469 : ℚ) ≤ (37120/1915067 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((37120/1915067 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (1440/13405469 : ℚ) ≤ (7120/2462229 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((7120/2462229 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (1440/13405469 : ℚ) ≤ (29404/3656037 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((29404/3656037 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q37]
  · exact he

theorem w18gap_A1_7_11_17_q37_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (97792/20717543 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q37) (γnew := (97792/20717543 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (71296/2959649 : ℚ) else if p = 7 then (9536/1268421 : ℚ) else (29404/3656037 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (71296/2959649 : ℚ); norm_num
    · show (0 : ℚ) < (9536/1268421 : ℚ); norm_num
    · show (0 : ℚ) < (29404/3656037 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (71296/2959649 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q37_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (9536/1268421 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q37_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (29404/3656037 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q37_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (97792/20717543 : ℚ) ≤ (71296/2959649 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((71296/2959649 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (97792/20717543 : ℚ) ≤ (9536/1268421 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((9536/1268421 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (97792/20717543 : ℚ) ≤ (29404/3656037 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((29404/3656037 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q37_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (1919360/711584181 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q37) (γnew := (1919360/711584181 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (168320/4650877 : ℚ) else if p = 11 then (9536/1268421 : ℚ) else (7120/2462229 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (168320/4650877 : ℚ); norm_num
    · show (0 : ℚ) < (9536/1268421 : ℚ); norm_num
    · show (0 : ℚ) < (7120/2462229 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (168320/4650877 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q37_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (9536/1268421 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q37_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (7120/2462229 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q37_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1919360/711584181 : ℚ) ≤ (168320/4650877 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((168320/4650877 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (1919360/711584181 : ℚ) ≤ (9536/1268421 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((9536/1268421 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (1919360/711584181 : ℚ) ≤ (7120/2462229 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((7120/2462229 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q37]
  · exact he

theorem w18gap_A1_7_11_17_q37_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (521600/32556139 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q37) (γnew := (521600/32556139 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (168320/4650877 : ℚ) else if p = 11 then (71296/2959649 : ℚ) else (37120/1915067 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (168320/4650877 : ℚ); norm_num
    · show (0 : ℚ) < (71296/2959649 : ℚ); norm_num
    · show (0 : ℚ) < (37120/1915067 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (168320/4650877 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q37_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (71296/2959649 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q37_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (37120/1915067 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q37_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (521600/32556139 : ℚ) ≤ (168320/4650877 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((168320/4650877 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (521600/32556139 : ℚ) ≤ (71296/2959649 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((71296/2959649 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
    · show (521600/32556139 : ℚ) ≤ (37120/1915067 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((37120/1915067 : ℚ) + (1 - w18delta_A1_7_11_17_q37)); norm_num [w18delta_A1_7_11_17_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q37_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (521600/32556139 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q37_7_11_17 he

theorem w18capgap_A1_7_11_17_q37_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (1919360/711584181 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q37_3_11_17 he

theorem w18capgap_A1_7_11_17_q37_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (97792/20717543 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q37_3_7_17 he

theorem w18capgap_A1_7_11_17_q37_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q37 ∨ 1 - w18delta_A1_7_11_17_q37 + (1440/13405469 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q37_3_7_11 he

theorem w18win_A1_7_11_17_q37 {M' : ℕ} (hq : Nat.Prime 37) (hqM' : ¬37 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((37 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (37 : ℚ) * (M' : ℚ))
    (hE52 : ((37 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (37 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 37 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q37) (γf := (fun p => if p = 3 then (521600/32556139 : ℚ) else if p = 7 then (1919360/711584181 : ℚ) else if p = 11 then (97792/20717543 : ℚ) else (1440/13405469 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 11 then 1 else 2)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (521600/32556139 : ℚ); norm_num
    · show (0 : ℚ) < (1919360/711584181 : ℚ); norm_num
    · show (0 : ℚ) < (97792/20717543 : ℚ); norm_num
    · show (0 : ℚ) < (1440/13405469 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q37_3 he
    · exact w18capgap_A1_7_11_17_q37_7 he
    · exact w18capgap_A1_7_11_17_q37_11 he
    · exact w18capgap_A1_7_11_17_q37_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q37_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q37_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q37_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q37_17 hv1 hv2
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

def w18delta_A1_7_13_17_q37 : ℚ := (977/29393 : ℚ)
theorem w18LBgt_A1_7_13_17_q37_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q37 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q37]

theorem w18LBgt_A1_7_13_17_q37_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q37 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q37_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q37 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q37_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q37 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q37_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q37 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q37]

theorem w18LBle_A1_7_13_17_q37_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q37 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q37_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q37 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q37_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q37 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q37_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (49744/2380833 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q37_3 hv1 hv2) hv
  have hγ : (49744/2380833 : ℚ) = w18delta_A1_7_13_17_q37 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q37_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (2640/205751 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q37_7 hv1 hv2) hv
  have hγ : (2640/205751 : ℚ) = w18delta_A1_7_13_17_q37 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q37_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (10440/382109 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q37_13 hv1 hv2) hv
  have hγ : (10440/382109 : ℚ) = w18delta_A1_7_13_17_q37 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q37_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (14880/499681 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q37) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q37_17 hv1 hv2) hv
  have hγ : (14880/499681 : ℚ) = w18delta_A1_7_13_17_q37 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q37]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q37_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (4096/5555277 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q37) (γnew := (4096/5555277 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2640/205751 : ℚ) else (49744/2380833 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2640/205751 : ℚ); norm_num
    · show (0 : ℚ) < (49744/2380833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (2640/205751 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q37_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (49744/2380833 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4096/5555277 : ℚ) ≤ (2640/205751 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((2640/205751 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (4096/5555277 : ℚ) ≤ (49744/2380833 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((49744/2380833 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q37]
  · exact he

theorem w18gap_A1_7_13_17_q37_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (155264/10316943 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q37) (γnew := (155264/10316943 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10440/382109 : ℚ) else (49744/2380833 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10440/382109 : ℚ); norm_num
    · show (0 : ℚ) < (49744/2380833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (10440/382109 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q37_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (49744/2380833 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (155264/10316943 : ℚ) ≤ (10440/382109 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((10440/382109 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (155264/10316943 : ℚ) ≤ (49744/2380833 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((49744/2380833 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q37_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (78592/4497129 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q37) (γnew := (78592/4497129 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (14880/499681 : ℚ) else (49744/2380833 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14880/499681 : ℚ); norm_num
    · show (0 : ℚ) < (49744/2380833 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (14880/499681 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q37_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (49744/2380833 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q37_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (78592/4497129 : ℚ) ≤ (14880/499681 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((14880/499681 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (78592/4497129 : ℚ) ≤ (49744/2380833 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((49744/2380833 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q37_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (384/54587 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q37) (γnew := (384/54587 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (10440/382109 : ℚ) else (2640/205751 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10440/382109 : ℚ); norm_num
    · show (0 : ℚ) < (2640/205751 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (10440/382109 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q37_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (2640/205751 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (384/54587 : ℚ) ≤ (10440/382109 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((10440/382109 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (384/54587 : ℚ) ≤ (2640/205751 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2640/205751 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q37_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (33024/3497767 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q37) (γnew := (33024/3497767 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (14880/499681 : ℚ) else (2640/205751 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14880/499681 : ℚ); norm_num
    · show (0 : ℚ) < (2640/205751 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (14880/499681 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q37_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (2640/205751 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q37_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (33024/3497767 : ℚ) ≤ (14880/499681 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((14880/499681 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (33024/3497767 : ℚ) ≤ (2640/205751 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2640/205751 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q37_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (155136/6495853 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q37) (γnew := (155136/6495853 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (14880/499681 : ℚ) else (10440/382109 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (14880/499681 : ℚ); norm_num
    · show (0 : ℚ) < (10440/382109 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (14880/499681 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q37_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (10440/382109 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q37_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (155136/6495853 : ℚ) ≤ (14880/499681 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((14880/499681 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (155136/6495853 : ℚ) ≤ (10440/382109 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((10440/382109 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q37_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (30976/104315757 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q37) (γnew := (30976/104315757 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (384/54587 : ℚ) else if p = 7 then (155264/10316943 : ℚ) else (4096/5555277 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (384/54587 : ℚ); norm_num
    · show (0 : ℚ) < (155264/10316943 : ℚ); norm_num
    · show (0 : ℚ) < (4096/5555277 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (384/54587 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q37_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (155264/10316943 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q37_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (4096/5555277 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q37_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (30976/104315757 : ℚ) ≤ (384/54587 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((384/54587 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (30976/104315757 : ℚ) ≤ (155264/10316943 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((155264/10316943 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (30976/104315757 : ℚ) ≤ (4096/5555277 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((4096/5555277 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc13 with h13v|h13v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q37]
  · exact he

theorem w18gap_A1_7_13_17_q37_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (867584/1605475053 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q37) (γnew := (867584/1605475053 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (33024/3497767 : ℚ) else if p = 7 then (78592/4497129 : ℚ) else (4096/5555277 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (33024/3497767 : ℚ); norm_num
    · show (0 : ℚ) < (78592/4497129 : ℚ); norm_num
    · show (0 : ℚ) < (4096/5555277 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (33024/3497767 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q37_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (78592/4497129 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q37_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (4096/5555277 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q37_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (867584/1605475053 : ℚ) ≤ (33024/3497767 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((33024/3497767 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (867584/1605475053 : ℚ) ≤ (78592/4497129 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((78592/4497129 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (867584/1605475053 : ℚ) ≤ (4096/5555277 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((4096/5555277 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q37]
  · exact he

theorem w18gap_A1_7_13_17_q37_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (227072/19487559 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q37) (γnew := (227072/19487559 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (155136/6495853 : ℚ) else if p = 13 then (78592/4497129 : ℚ) else (155264/10316943 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (155136/6495853 : ℚ); norm_num
    · show (0 : ℚ) < (78592/4497129 : ℚ); norm_num
    · show (0 : ℚ) < (155264/10316943 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (155136/6495853 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q37_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (78592/4497129 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q37_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (155264/10316943 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q37_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (227072/19487559 : ℚ) ≤ (155136/6495853 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((155136/6495853 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (227072/19487559 : ℚ) ≤ (78592/4497129 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((78592/4497129 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (227072/19487559 : ℚ) ≤ (155264/10316943 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((155264/10316943 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q37_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (23808/6495853 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q37) (γnew := (23808/6495853 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (155136/6495853 : ℚ) else if p = 13 then (33024/3497767 : ℚ) else (384/54587 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (155136/6495853 : ℚ); norm_num
    · show (0 : ℚ) < (33024/3497767 : ℚ); norm_num
    · show (0 : ℚ) < (384/54587 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (155136/6495853 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q37_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (33024/3497767 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q37_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (384/54587 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q37_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q37_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q37_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (23808/6495853 : ℚ) ≤ (155136/6495853 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((155136/6495853 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (23808/6495853 : ℚ) ≤ (33024/3497767 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((33024/3497767 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
    · show (23808/6495853 : ℚ) ≤ (384/54587 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((384/54587 : ℚ) + (1 - w18delta_A1_7_13_17_q37)); norm_num [w18delta_A1_7_13_17_q37]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_13_17_q37_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (23808/6495853 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q37_7_13_17 he

theorem w18capgap_A1_7_13_17_q37_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (227072/19487559 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q37_3_13_17 he

theorem w18capgap_A1_7_13_17_q37_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (867584/1605475053 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q37_3_7_17 he

theorem w18capgap_A1_7_13_17_q37_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q37 ∨ 1 - w18delta_A1_7_13_17_q37 + (30976/104315757 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q37_3_7_13 he

theorem w18win_A1_7_13_17_q37 {M' : ℕ} (hq : Nat.Prime 37) (hqM' : ¬37 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((37 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (37 : ℚ) * (M' : ℚ))
    (hE52 : ((37 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (37 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 37 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q37) (γf := (fun p => if p = 3 then (23808/6495853 : ℚ) else if p = 7 then (227072/19487559 : ℚ) else if p = 13 then (867584/1605475053 : ℚ) else (30976/104315757 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q37]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (23808/6495853 : ℚ); norm_num
    · show (0 : ℚ) < (227072/19487559 : ℚ); norm_num
    · show (0 : ℚ) < (867584/1605475053 : ℚ); norm_num
    · show (0 : ℚ) < (30976/104315757 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q37_3 he
    · exact w18capgap_A1_7_13_17_q37_7 he
    · exact w18capgap_A1_7_13_17_q37_13 he
    · exact w18capgap_A1_7_13_17_q37_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q37_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q37_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q37_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q37_17 hv1 hv2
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
    have h31 : (3 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_11_13_q41 : ℚ := (447/7007 : ℚ)
theorem w18LBgt_A1_7_11_13_q41_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q41 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q41]

theorem w18LBgt_A1_7_11_13_q41_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q41 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q41_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q41 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q41_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q41 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q41_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q41 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q41]

theorem w18LBle_A1_7_11_13_q41_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q41 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q41_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q41 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q41_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q41 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q41_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5062/189189 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q41_3 hv1 hv2) hv
  have hγ : (5062/189189 : ℚ) = w18delta_A1_7_11_13_q41 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q41_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (304/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q41_7 hv1 hv2) hv
  have hγ : (304/7007 : ℚ) = w18delta_A1_7_11_13_q41 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q41_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (4280/77077 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q41_11 hv1 hv2) hv
  have hγ : (4280/77077 : ℚ) = w18delta_A1_7_11_13_q41 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q41_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5272/91091 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q41_13 hv1 hv2) hv
  have hγ : (5272/91091 : ℚ) = w18delta_A1_7_11_13_q41 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q41_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (64/9009 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q41) (γnew := (64/9009 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (304/7007 : ℚ) else (5062/189189 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (304/7007 : ℚ); norm_num
    · show (0 : ℚ) < (5062/189189 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (304/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q41_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5062/189189 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (64/9009 : ℚ) ≤ (304/7007 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((304/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (64/9009 : ℚ) ≤ (5062/189189 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((5062/189189 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q41]
  · exact he

theorem w18gap_A1_7_11_13_q41_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (13040/693693 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q41) (γnew := (13040/693693 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4280/77077 : ℚ) else (5062/189189 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4280/77077 : ℚ); norm_num
    · show (0 : ℚ) < (5062/189189 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (4280/77077 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q41_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5062/189189 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (13040/693693 : ℚ) ≤ (4280/77077 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4280/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (13040/693693 : ℚ) ≤ (5062/189189 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((5062/189189 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q41_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (1328/63063 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q41) (γnew := (1328/63063 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5272/91091 : ℚ) else (5062/189189 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5272/91091 : ℚ); norm_num
    · show (0 : ℚ) < (5062/189189 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5272/91091 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q41_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5062/189189 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1328/63063 : ℚ) ≤ (5272/91091 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((5272/91091 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (1328/63063 : ℚ) ≤ (5062/189189 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((5062/189189 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q41_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (2720/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q41) (γnew := (2720/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (4280/77077 : ℚ) else (304/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4280/77077 : ℚ); norm_num
    · show (0 : ℚ) < (304/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (4280/77077 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q41_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (304/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2720/77077 : ℚ) ≤ (4280/77077 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((4280/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (2720/77077 : ℚ) ≤ (304/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((304/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q41_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (3424/91091 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q41) (γnew := (3424/91091 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (5272/91091 : ℚ) else (304/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5272/91091 : ℚ); norm_num
    · show (0 : ℚ) < (304/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5272/91091 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q41_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (304/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3424/91091 : ℚ) ≤ (5272/91091 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((5272/91091 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (3424/91091 : ℚ) ≤ (304/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((304/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q41_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (49760/1002001 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q41) (γnew := (49760/1002001 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (5272/91091 : ℚ) else (4280/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5272/91091 : ℚ); norm_num
    · show (0 : ℚ) < (4280/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (5272/91091 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q41_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (4280/77077 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q41_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (49760/1002001 : ℚ) ≤ (5272/91091 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((5272/91091 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (49760/1002001 : ℚ) ≤ (4280/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4280/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q41_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (48800/7630623 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q41) (γnew := (48800/7630623 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2720/77077 : ℚ) else if p = 7 then (13040/693693 : ℚ) else (64/9009 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2720/77077 : ℚ); norm_num
    · show (0 : ℚ) < (13040/693693 : ℚ); norm_num
    · show (0 : ℚ) < (64/9009 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (2720/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q41_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (13040/693693 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q41_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (64/9009 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q41_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (48800/7630623 : ℚ) ≤ (2720/77077 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2720/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (48800/7630623 : ℚ) ≤ (13040/693693 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((13040/693693 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (48800/7630623 : ℚ) ≤ (64/9009 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((64/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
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
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q41]
  · exact he

theorem w18gap_A1_7_11_13_q41_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (32/21021 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q41) (γnew := (32/21021 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3424/91091 : ℚ) else if p = 7 then (1328/63063 : ℚ) else (64/9009 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3424/91091 : ℚ); norm_num
    · show (0 : ℚ) < (1328/63063 : ℚ); norm_num
    · show (0 : ℚ) < (64/9009 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (3424/91091 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q41_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (1328/63063 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q41_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (64/9009 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q41_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (32/21021 : ℚ) ≤ (3424/91091 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3424/91091 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (32/21021 : ℚ) ≤ (1328/63063 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1328/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (32/21021 : ℚ) ≤ (64/9009 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((64/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_11_13_q41]
  · exact he

theorem w18gap_A1_7_11_13_q41_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (3040/231231 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q41) (γnew := (3040/231231 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (49760/1002001 : ℚ) else if p = 11 then (1328/63063 : ℚ) else (13040/693693 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (49760/1002001 : ℚ); norm_num
    · show (0 : ℚ) < (1328/63063 : ℚ); norm_num
    · show (0 : ℚ) < (13040/693693 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (49760/1002001 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q41_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (1328/63063 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q41_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (13040/693693 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q41_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3040/231231 : ℚ) ≤ (49760/1002001 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((49760/1002001 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (3040/231231 : ℚ) ≤ (1328/63063 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1328/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (3040/231231 : ℚ) ≤ (13040/693693 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((13040/693693 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q41_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (29600/1002001 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q41) (γnew := (29600/1002001 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (49760/1002001 : ℚ) else if p = 11 then (3424/91091 : ℚ) else (2720/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (49760/1002001 : ℚ); norm_num
    · show (0 : ℚ) < (3424/91091 : ℚ); norm_num
    · show (0 : ℚ) < (2720/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (49760/1002001 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q41_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (3424/91091 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q41_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (2720/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q41_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (29600/1002001 : ℚ) ≤ (49760/1002001 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((49760/1002001 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (29600/1002001 : ℚ) ≤ (3424/91091 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((3424/91091 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
    · show (29600/1002001 : ℚ) ≤ (2720/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2720/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q41)); norm_num [w18delta_A1_7_11_13_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q41_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (29600/1002001 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q41_7_11_13 he

theorem w18capgap_A1_7_11_13_q41_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (3040/231231 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q41_3_11_13 he

theorem w18capgap_A1_7_11_13_q41_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (32/21021 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q41_3_7_13 he

theorem w18capgap_A1_7_11_13_q41_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q41 ∨ 1 - w18delta_A1_7_11_13_q41 + (48800/7630623 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q41_3_7_11 he

theorem w18win_A1_7_11_13_q41 {M' : ℕ} (hq : Nat.Prime 41) (hqM' : ¬41 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((41 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (41 : ℚ) * (M' : ℚ))
    (hE52 : ((41 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (41 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 41 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q41) (γf := (fun p => if p = 3 then (29600/1002001 : ℚ) else if p = 7 then (3040/231231 : ℚ) else if p = 11 then (32/21021 : ℚ) else (48800/7630623 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (29600/1002001 : ℚ); norm_num
    · show (0 : ℚ) < (3040/231231 : ℚ); norm_num
    · show (0 : ℚ) < (32/21021 : ℚ); norm_num
    · show (0 : ℚ) < (48800/7630623 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q41_3 he
    · exact w18capgap_A1_7_11_13_q41_7 he
    · exact w18capgap_A1_7_11_13_q41_11 he
    · exact w18capgap_A1_7_11_13_q41_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q41_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q41_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q41_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q41_13 hv1 hv2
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

def w18delta_A1_7_11_17_q41 : ℚ := (1249/27489 : ℚ)
theorem w18LBgt_A1_7_11_17_q41_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q41 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q41]

theorem w18LBgt_A1_7_11_17_q41_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q41 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q41_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q41 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q41_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q41 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q41_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q41 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q41]

theorem w18LBle_A1_7_11_17_q41_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q41 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q41_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q41 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q41_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q41 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q41_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2078/247401 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q41_3 hv1 hv2) hv
  have hγ : (2078/247401 : ℚ) = w18delta_A1_7_11_17_q41 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q41_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (688/27489 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q41_7 hv1 hv2) hv
  have hγ : (688/27489 : ℚ) = w18delta_A1_7_11_17_q41 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q41_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (11240/302379 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q41_11 hv1 hv2) hv
  have hγ : (11240/302379 : ℚ) = w18delta_A1_7_11_17_q41 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q41_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (19616/467313 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q41_17 hv1 hv2) hv
  have hγ : (19616/467313 : ℚ) = w18delta_A1_7_11_17_q41 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q41_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (1076/192423 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q41) (γnew := (1076/192423 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (688/27489 : ℚ) else (2078/247401 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (688/27489 : ℚ); norm_num
    · show (0 : ℚ) < (2078/247401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (688/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q41_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2078/247401 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1076/192423 : ℚ) ≤ (688/27489 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((688/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (1076/192423 : ℚ) ≤ (2078/247401 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2078/247401 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q41]
  · exact he

theorem w18gap_A1_7_11_17_q41_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (400/907137 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q41) (γnew := (400/907137 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (11240/302379 : ℚ) else (2078/247401 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (11240/302379 : ℚ); norm_num
    · show (0 : ℚ) < (2078/247401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (11240/302379 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q41_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2078/247401 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (400/907137 : ℚ) ≤ (11240/302379 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((11240/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (400/907137 : ℚ) ≤ (2078/247401 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2078/247401 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q41]
  · exact he

theorem w18gap_A1_7_11_17_q41_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2368/467313 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q41) (γnew := (2368/467313 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (19616/467313 : ℚ) else (2078/247401 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19616/467313 : ℚ); norm_num
    · show (0 : ℚ) < (2078/247401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (19616/467313 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q41_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2078/247401 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2368/467313 : ℚ) ≤ (19616/467313 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((19616/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (2368/467313 : ℚ) ≤ (2078/247401 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2078/247401 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q41_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (5120/302379 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q41) (γnew := (5120/302379 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (11240/302379 : ℚ) else (688/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (11240/302379 : ℚ); norm_num
    · show (0 : ℚ) < (688/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (11240/302379 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q41_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (688/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (5120/302379 : ℚ) ≤ (11240/302379 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((11240/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (5120/302379 : ℚ) ≤ (688/27489 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((688/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q41_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (10112/467313 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q41) (γnew := (10112/467313 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (19616/467313 : ℚ) else (688/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19616/467313 : ℚ); norm_num
    · show (0 : ℚ) < (688/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (19616/467313 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q41_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (688/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10112/467313 : ℚ) ≤ (19616/467313 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((19616/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (10112/467313 : ℚ) ≤ (688/27489 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((688/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q41_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (173440/5140443 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q41) (γnew := (173440/5140443 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (19616/467313 : ℚ) else (11240/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19616/467313 : ℚ); norm_num
    · show (0 : ℚ) < (11240/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (19616/467313 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q41_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (11240/302379 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q41_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (173440/5140443 : ℚ) ≤ (19616/467313 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((19616/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (173440/5140443 : ℚ) ≤ (11240/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((11240/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q41_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (640/14816571 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q41) (γnew := (640/14816571 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5120/302379 : ℚ) else if p = 7 then (400/907137 : ℚ) else (1076/192423 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (5120/302379 : ℚ); norm_num
    · show (0 : ℚ) < (400/907137 : ℚ); norm_num
    · show (0 : ℚ) < (1076/192423 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (5120/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q41_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (400/907137 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q41_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (1076/192423 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q41_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (640/14816571 : ℚ) ≤ (5120/302379 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((5120/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (640/14816571 : ℚ) ≤ (400/907137 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((400/907137 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (640/14816571 : ℚ) ≤ (1076/192423 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((1076/192423 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 ∨ e' 7 = 3 := by omega
    have h11v : e' 11 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v|h7v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q41]
  · exact he

theorem w18gap_A1_7_11_17_q41_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (7424/3271191 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q41) (γnew := (7424/3271191 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10112/467313 : ℚ) else if p = 7 then (2368/467313 : ℚ) else (1076/192423 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (10112/467313 : ℚ); norm_num
    · show (0 : ℚ) < (2368/467313 : ℚ); norm_num
    · show (0 : ℚ) < (1076/192423 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (10112/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q41_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2368/467313 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q41_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (1076/192423 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q41_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (7424/3271191 : ℚ) ≤ (10112/467313 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((10112/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (7424/3271191 : ℚ) ≤ (2368/467313 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((2368/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (7424/3271191 : ℚ) ≤ (1076/192423 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((1076/192423 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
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
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q41]
  · exact he

theorem w18gap_A1_7_11_17_q41_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (64640/262162593 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q41) (γnew := (64640/262162593 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (173440/5140443 : ℚ) else if p = 11 then (2368/467313 : ℚ) else (400/907137 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (173440/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (2368/467313 : ℚ); norm_num
    · show (0 : ℚ) < (400/907137 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (173440/5140443 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q41_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (2368/467313 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q41_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (400/907137 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q41_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (64640/262162593 : ℚ) ≤ (173440/5140443 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((173440/5140443 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (64640/262162593 : ℚ) ≤ (2368/467313 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2368/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (64640/262162593 : ℚ) ≤ (400/907137 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((400/907137 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q41]
  · exact he

theorem w18gap_A1_7_11_17_q41_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (69760/5140443 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q41) (γnew := (69760/5140443 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (173440/5140443 : ℚ) else if p = 11 then (10112/467313 : ℚ) else (5120/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (173440/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (10112/467313 : ℚ); norm_num
    · show (0 : ℚ) < (5120/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (173440/5140443 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q41_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (10112/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q41_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (5120/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q41_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (69760/5140443 : ℚ) ≤ (173440/5140443 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((173440/5140443 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (69760/5140443 : ℚ) ≤ (10112/467313 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((10112/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
    · show (69760/5140443 : ℚ) ≤ (5120/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((5120/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q41)); norm_num [w18delta_A1_7_11_17_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q41_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (69760/5140443 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q41_7_11_17 he

theorem w18capgap_A1_7_11_17_q41_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (64640/262162593 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q41_3_11_17 he

theorem w18capgap_A1_7_11_17_q41_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (7424/3271191 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q41_3_7_17 he

theorem w18capgap_A1_7_11_17_q41_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q41 ∨ 1 - w18delta_A1_7_11_17_q41 + (640/14816571 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q41_3_7_11 he

theorem w18win_A1_7_11_17_q41 {M' : ℕ} (hq : Nat.Prime 41) (hqM' : ¬41 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((41 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (41 : ℚ) * (M' : ℚ))
    (hE52 : ((41 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (41 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 41 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q41) (γf := (fun p => if p = 3 then (69760/5140443 : ℚ) else if p = 7 then (64640/262162593 : ℚ) else if p = 11 then (7424/3271191 : ℚ) else (640/14816571 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 3 else if p = 11 then 1 else 2)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (69760/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (64640/262162593 : ℚ); norm_num
    · show (0 : ℚ) < (7424/3271191 : ℚ); norm_num
    · show (0 : ℚ) < (640/14816571 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q41_3 he
    · exact w18capgap_A1_7_11_17_q41_7 he
    · exact w18capgap_A1_7_11_17_q41_11 he
    · exact w18capgap_A1_7_11_17_q41_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q41_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q41_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q41_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q41_17 hv1 hv2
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

def w18delta_A1_7_13_17_q41 : ℚ := (333/10829 : ℚ)
theorem w18LBgt_A1_7_13_17_q41_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q41 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q41]

theorem w18LBgt_A1_7_13_17_q41_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q41 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q41_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q41 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q41_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q41 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q41_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q41 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q41]

theorem w18LBle_A1_7_13_17_q41_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q41 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q41_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q41 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q41_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q41 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q41_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16144/877149 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q41_3 hv1 hv2) hv
  have hγ : (16144/877149 : ℚ) = w18delta_A1_7_13_17_q41 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q41_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16/1547 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q41_7 hv1 hv2) hv
  have hγ : (16/1547 : ℚ) = w18delta_A1_7_13_17_q41 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q41_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (3496/140777 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q41_13 hv1 hv2) hv
  have hγ : (3496/140777 : ℚ) = w18delta_A1_7_13_17_q41 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q41_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5024/184093 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q41) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q41_17 hv1 hv2) hv
  have hγ : (5024/184093 : ℚ) = w18delta_A1_7_13_17_q41 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q41]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q41_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5536/877149 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q41) (γnew := (5536/877149 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (16/1547 : ℚ) else (16144/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16/1547 : ℚ); norm_num
    · show (0 : ℚ) < (16144/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16/1547 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q41_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16144/877149 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (5536/877149 : ℚ) ≤ (16/1547 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((16/1547 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (5536/877149 : ℚ) ≤ (16144/877149 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((16144/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q41]
  · exact he

theorem w18gap_A1_7_13_17_q41_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (47744/3800979 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q41) (γnew := (47744/3800979 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3496/140777 : ℚ) else (16144/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3496/140777 : ℚ); norm_num
    · show (0 : ℚ) < (16144/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (3496/140777 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q41_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16144/877149 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (47744/3800979 : ℚ) ≤ (3496/140777 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3496/140777 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (47744/3800979 : ℚ) ≤ (16144/877149 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((16144/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q41_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (24832/1656837 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q41) (γnew := (24832/1656837 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5024/184093 : ℚ) else (16144/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5024/184093 : ℚ); norm_num
    · show (0 : ℚ) < (16144/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5024/184093 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q41_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16144/877149 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q41_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (24832/1656837 : ℚ) ≤ (5024/184093 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((5024/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (24832/1656837 : ℚ) ≤ (16144/877149 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((16144/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q41_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (640/140777 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q41) (γnew := (640/140777 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (3496/140777 : ℚ) else (16/1547 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3496/140777 : ℚ); norm_num
    · show (0 : ℚ) < (16/1547 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (3496/140777 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q41_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16/1547 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (640/140777 : ℚ) ≤ (3496/140777 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3496/140777 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (640/140777 : ℚ) ≤ (16/1547 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((16/1547 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q41]
  · exact he

theorem w18gap_A1_7_13_17_q41_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (1280/184093 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q41) (γnew := (1280/184093 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (5024/184093 : ℚ) else (16/1547 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5024/184093 : ℚ); norm_num
    · show (0 : ℚ) < (16/1547 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5024/184093 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q41_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (16/1547 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q41_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1280/184093 : ℚ) ≤ (5024/184093 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((5024/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (1280/184093 : ℚ) ≤ (16/1547 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((16/1547 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q41_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (51200/2393209 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q41) (γnew := (51200/2393209 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (5024/184093 : ℚ) else (3496/140777 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5024/184093 : ℚ); norm_num
    · show (0 : ℚ) < (3496/140777 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5024/184093 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q41_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (3496/140777 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q41_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (51200/2393209 : ℚ) ≤ (5024/184093 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((5024/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (51200/2393209 : ℚ) ≤ (3496/140777 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3496/140777 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q41_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (2048/3800979 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q41) (γnew := (2048/3800979 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (640/140777 : ℚ) else if p = 7 then (47744/3800979 : ℚ) else (5536/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (640/140777 : ℚ); norm_num
    · show (0 : ℚ) < (47744/3800979 : ℚ); norm_num
    · show (0 : ℚ) < (5536/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (640/140777 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q41_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (47744/3800979 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q41_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5536/877149 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q41_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2048/3800979 : ℚ) ≤ (640/140777 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((640/140777 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (2048/3800979 : ℚ) ≤ (47744/3800979 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((47744/3800979 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (2048/3800979 : ℚ) ≤ (5536/877149 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((5536/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q41]
  · exact he

theorem w18gap_A1_7_13_17_q41_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (4864/1656837 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q41) (γnew := (4864/1656837 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1280/184093 : ℚ) else if p = 7 then (24832/1656837 : ℚ) else (5536/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1280/184093 : ℚ); norm_num
    · show (0 : ℚ) < (24832/1656837 : ℚ); norm_num
    · show (0 : ℚ) < (5536/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (1280/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q41_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (24832/1656837 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q41_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (5536/877149 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q41_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4864/1656837 : ℚ) ≤ (1280/184093 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((1280/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (4864/1656837 : ℚ) ≤ (24832/1656837 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((24832/1656837 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (4864/1656837 : ℚ) ≤ (5536/877149 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((5536/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q41]
  · exact he

theorem w18gap_A1_7_13_17_q41_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (65792/7179627 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q41) (γnew := (65792/7179627 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (51200/2393209 : ℚ) else if p = 13 then (24832/1656837 : ℚ) else (47744/3800979 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (51200/2393209 : ℚ); norm_num
    · show (0 : ℚ) < (24832/1656837 : ℚ); norm_num
    · show (0 : ℚ) < (47744/3800979 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (51200/2393209 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q41_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (24832/1656837 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q41_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (47744/3800979 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q41_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (65792/7179627 : ℚ) ≤ (51200/2393209 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((51200/2393209 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (65792/7179627 : ℚ) ≤ (24832/1656837 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((24832/1656837 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (65792/7179627 : ℚ) ≤ (47744/3800979 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((47744/3800979 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q41_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (2816/2393209 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q41) (γnew := (2816/2393209 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (51200/2393209 : ℚ) else if p = 13 then (1280/184093 : ℚ) else (640/140777 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (51200/2393209 : ℚ); norm_num
    · show (0 : ℚ) < (1280/184093 : ℚ); norm_num
    · show (0 : ℚ) < (640/140777 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (51200/2393209 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q41_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (1280/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q41_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (640/140777 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q41_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q41_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q41_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2816/2393209 : ℚ) ≤ (51200/2393209 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((51200/2393209 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (2816/2393209 : ℚ) ≤ (1280/184093 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1280/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
    · show (2816/2393209 : ℚ) ≤ (640/140777 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((640/140777 : ℚ) + (1 - w18delta_A1_7_13_17_q41)); norm_num [w18delta_A1_7_13_17_q41]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q41]
  · exact he

theorem w18capgap_A1_7_13_17_q41_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (2816/2393209 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q41_7_13_17 he

theorem w18capgap_A1_7_13_17_q41_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (65792/7179627 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q41_3_13_17 he

theorem w18capgap_A1_7_13_17_q41_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (4864/1656837 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q41_3_7_17 he

theorem w18capgap_A1_7_13_17_q41_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q41 ∨ 1 - w18delta_A1_7_13_17_q41 + (2048/3800979 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q41_3_7_13 he

theorem w18win_A1_7_13_17_q41 {M' : ℕ} (hq : Nat.Prime 41) (hqM' : ¬41 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((41 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (41 : ℚ) * (M' : ℚ))
    (hE52 : ((41 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (41 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 41 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q41) (γf := (fun p => if p = 3 then (2816/2393209 : ℚ) else if p = 7 then (65792/7179627 : ℚ) else if p = 13 then (4864/1656837 : ℚ) else (2048/3800979 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q41]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (2816/2393209 : ℚ); norm_num
    · show (0 : ℚ) < (65792/7179627 : ℚ); norm_num
    · show (0 : ℚ) < (4864/1656837 : ℚ); norm_num
    · show (0 : ℚ) < (2048/3800979 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q41_3 he
    · exact w18capgap_A1_7_13_17_q41_7 he
    · exact w18capgap_A1_7_13_17_q41_13 he
    · exact w18capgap_A1_7_13_17_q41_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q41_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q41_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q41_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q41_17 hv1 hv2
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
    have h31 : (3 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

set_option maxHeartbeats 6400000 in
theorem w18_windowQ_betaA_q37_41 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) → (77 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    q ∈ ([37,41] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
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
  · -- q = 37
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (37 : ℚ) / ((37 : ℚ) + 1)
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
        exact hgr M 37 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q37 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q37 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q37 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
  · -- q = 41
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (41 : ℚ) / ((41 : ℚ) + 1)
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
        exact hgr M 41 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q41 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q41 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q41 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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