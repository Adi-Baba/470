import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaA_q43_47)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualA_f5` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualA_f5 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) →
      (77 : ℤ) ≤ slack (M * q) D


def w18delta_A1_7_11_13_q43 : ℚ := (691/11011 : ℚ)
theorem w18LBgt_A1_7_11_13_q43_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q43 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q43]

theorem w18LBgt_A1_7_11_13_q43_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q43 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q43_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q43 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q43_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q43 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q43_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q43 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q43]

theorem w18LBle_A1_7_11_13_q43_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q43 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q43_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q43 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q43_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q43 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q43_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (7646/297297 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q43_3 hv1 hv2) hv
  have hγ : (7646/297297 : ℚ) = w18delta_A1_7_11_13_q43 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q43_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (3264/77077 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q43_7 hv1 hv2) hv
  have hγ : (3264/77077 : ℚ) = w18delta_A1_7_11_13_q43 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q43_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (600/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q43_11 hv1 hv2) hv
  have hγ : (600/11011 : ℚ) = w18delta_A1_7_11_13_q43 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q43_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (8136/143143 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q43_13 hv1 hv2) hv
  have hγ : (8136/143143 : ℚ) = w18delta_A1_7_11_13_q43 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q43_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (4208/693693 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q43) (γnew := (4208/693693 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3264/77077 : ℚ) else (7646/297297 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3264/77077 : ℚ); norm_num
    · show (0 : ℚ) < (7646/297297 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (3264/77077 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q43_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (7646/297297 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4208/693693 : ℚ) ≤ (3264/77077 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3264/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (4208/693693 : ℚ) ≤ (7646/297297 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((7646/297297 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q43]
  · exact he

theorem w18gap_A1_7_11_13_q43_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (160/9009 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q43) (γnew := (160/9009 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (600/11011 : ℚ) else (7646/297297 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (600/11011 : ℚ); norm_num
    · show (0 : ℚ) < (7646/297297 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (600/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q43_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (7646/297297 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (160/9009 : ℚ) ≤ (600/11011 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((600/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (160/9009 : ℚ) ≤ (7646/297297 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((7646/297297 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q43_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (1984/99099 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q43) (γnew := (1984/99099 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (8136/143143 : ℚ) else (7646/297297 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8136/143143 : ℚ); norm_num
    · show (0 : ℚ) < (7646/297297 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (8136/143143 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q43_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (7646/297297 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1984/99099 : ℚ) ≤ (8136/143143 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((8136/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (1984/99099 : ℚ) ≤ (7646/297297 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((7646/297297 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q43_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (240/7007 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q43) (γnew := (240/7007 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (600/11011 : ℚ) else (3264/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (600/11011 : ℚ); norm_num
    · show (0 : ℚ) < (3264/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (600/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q43_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (3264/77077 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (240/7007 : ℚ) ≤ (600/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((600/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (240/7007 : ℚ) ≤ (3264/77077 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((3264/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q43_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (5232/143143 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q43) (γnew := (5232/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (8136/143143 : ℚ) else (3264/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8136/143143 : ℚ); norm_num
    · show (0 : ℚ) < (3264/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (8136/143143 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q43_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (3264/77077 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (5232/143143 : ℚ) ≤ (8136/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((8136/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (5232/143143 : ℚ) ≤ (3264/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((3264/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q43_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (6960/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q43) (γnew := (6960/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (8136/143143 : ℚ) else (600/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8136/143143 : ℚ); norm_num
    · show (0 : ℚ) < (600/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (8136/143143 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q43_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (600/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q43_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6960/143143 : ℚ) ≤ (8136/143143 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((8136/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (6960/143143 : ℚ) ≤ (600/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((600/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q43_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (5840/1090089 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q43) (γnew := (5840/1090089 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (240/7007 : ℚ) else if p = 7 then (160/9009 : ℚ) else (4208/693693 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (240/7007 : ℚ); norm_num
    · show (0 : ℚ) < (160/9009 : ℚ); norm_num
    · show (0 : ℚ) < (4208/693693 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (240/7007 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q43_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (160/9009 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q43_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (4208/693693 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q43_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5840/1090089 : ℚ) ≤ (240/7007 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((240/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (5840/1090089 : ℚ) ≤ (160/9009 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((160/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (5840/1090089 : ℚ) ≤ (4208/693693 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((4208/693693 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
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
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q43]
  · exact he

theorem w18gap_A1_7_11_13_q43_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (16/33033 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q43) (γnew := (16/33033 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5232/143143 : ℚ) else if p = 7 then (1984/99099 : ℚ) else (4208/693693 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (5232/143143 : ℚ); norm_num
    · show (0 : ℚ) < (1984/99099 : ℚ); norm_num
    · show (0 : ℚ) < (4208/693693 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (5232/143143 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q43_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (1984/99099 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q43_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (4208/693693 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q43_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (16/33033 : ℚ) ≤ (5232/143143 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((5232/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (16/33033 : ℚ) ≤ (1984/99099 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1984/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (16/33033 : ℚ) ≤ (4208/693693 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((4208/693693 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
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
    rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_11_13_q43]
  · exact he

theorem w18gap_A1_7_11_13_q43_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (400/33033 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q43) (γnew := (400/33033 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6960/143143 : ℚ) else if p = 11 then (1984/99099 : ℚ) else (160/9009 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6960/143143 : ℚ); norm_num
    · show (0 : ℚ) < (1984/99099 : ℚ); norm_num
    · show (0 : ℚ) < (160/9009 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (6960/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q43_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (1984/99099 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q43_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (160/9009 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q43_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (400/33033 : ℚ) ≤ (6960/143143 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((6960/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (400/33033 : ℚ) ≤ (1984/99099 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1984/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (400/33033 : ℚ) ≤ (160/9009 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((160/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q43_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (4080/143143 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q43) (γnew := (4080/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (6960/143143 : ℚ) else if p = 11 then (5232/143143 : ℚ) else (240/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6960/143143 : ℚ); norm_num
    · show (0 : ℚ) < (5232/143143 : ℚ); norm_num
    · show (0 : ℚ) < (240/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (6960/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q43_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (5232/143143 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q43_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (240/7007 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q43_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4080/143143 : ℚ) ≤ (6960/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((6960/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (4080/143143 : ℚ) ≤ (5232/143143 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((5232/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
    · show (4080/143143 : ℚ) ≤ (240/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((240/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q43)); norm_num [w18delta_A1_7_11_13_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q43_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (4080/143143 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q43_7_11_13 he

theorem w18capgap_A1_7_11_13_q43_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (400/33033 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q43_3_11_13 he

theorem w18capgap_A1_7_11_13_q43_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (16/33033 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q43_3_7_13 he

theorem w18capgap_A1_7_11_13_q43_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q43 ∨ 1 - w18delta_A1_7_11_13_q43 + (5840/1090089 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q43_3_7_11 he

theorem w18win_A1_7_11_13_q43 {M' : ℕ} (hq : Nat.Prime 43) (hqM' : ¬43 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((43 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (43 : ℚ) * (M' : ℚ))
    (hE52 : ((43 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (43 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 43 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q43) (γf := (fun p => if p = 3 then (4080/143143 : ℚ) else if p = 7 then (400/33033 : ℚ) else if p = 11 then (16/33033 : ℚ) else (5840/1090089 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 2 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (4080/143143 : ℚ); norm_num
    · show (0 : ℚ) < (400/33033 : ℚ); norm_num
    · show (0 : ℚ) < (16/33033 : ℚ); norm_num
    · show (0 : ℚ) < (5840/1090089 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q43_3 he
    · exact w18capgap_A1_7_11_13_q43_7 he
    · exact w18capgap_A1_7_11_13_q43_11 he
    · exact w18capgap_A1_7_11_13_q43_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q43_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q43_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q43_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q43_13 hv1 hv2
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

def w18delta_A1_7_11_17_q43 : ℚ := (639/14399 : ℚ)
theorem w18LBgt_A1_7_11_17_q43_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q43 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q43]

theorem w18LBgt_A1_7_11_17_q43_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q43 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q43_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q43 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q43_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q43 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q43_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q43 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q43]

theorem w18LBle_A1_7_11_17_q43_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q43 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q43_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q43 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q43_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q43 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q43_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2854/388773 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q43_3 hv1 hv2) hv
  have hγ : (2854/388773 : ℚ) = w18delta_A1_7_11_17_q43 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q43_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2416/100793 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q43_7 hv1 hv2) hv
  have hγ : (2416/100793 : ℚ) = w18delta_A1_7_11_17_q43 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q43_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (520/14399 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q43_11 hv1 hv2) hv
  have hγ : (520/14399 : ℚ) = w18delta_A1_7_11_17_q43 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q43_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (10016/244783 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q43_17 hv1 hv2) hv
  have hγ : (10016/244783 : ℚ) = w18delta_A1_7_11_17_q43 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q43_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (9596/2116653 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q43) (γnew := (9596/2116653 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2416/100793 : ℚ) else (2854/388773 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2416/100793 : ℚ); norm_num
    · show (0 : ℚ) < (2854/388773 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2416/100793 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q43_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2854/388773 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (9596/2116653 : ℚ) ≤ (2416/100793 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((2416/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (9596/2116653 : ℚ) ≤ (2854/388773 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2854/388773 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q43]
  · exact he

theorem w18gap_A1_7_11_17_q43_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (28300/4276503 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q43) (γnew := (28300/4276503 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (520/14399 : ℚ) else (2854/388773 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (520/14399 : ℚ); norm_num
    · show (0 : ℚ) < (2854/388773 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (520/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q43_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2854/388773 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (28300/4276503 : ℚ) ≤ (520/14399 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((520/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (28300/4276503 : ℚ) ≤ (2854/388773 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2854/388773 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q43]
  · exact he

theorem w18gap_A1_7_11_17_q43_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2944/734349 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q43) (γnew := (2944/734349 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10016/244783 : ℚ) else (2854/388773 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10016/244783 : ℚ); norm_num
    · show (0 : ℚ) < (2854/388773 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (10016/244783 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q43_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2854/388773 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2944/734349 : ℚ) ≤ (10016/244783 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((10016/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (2944/734349 : ℚ) ≤ (2854/388773 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2854/388773 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q43_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (1600/100793 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q43) (γnew := (1600/100793 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (520/14399 : ℚ) else (2416/100793 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (520/14399 : ℚ); norm_num
    · show (0 : ℚ) < (2416/100793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (520/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q43_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2416/100793 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1600/100793 : ℚ) ≤ (520/14399 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((520/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (1600/100793 : ℚ) ≤ (2416/100793 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((2416/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q43_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (35264/1713481 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q43) (γnew := (35264/1713481 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (10016/244783 : ℚ) else (2416/100793 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10016/244783 : ℚ); norm_num
    · show (0 : ℚ) < (2416/100793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (10016/244783 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q43_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2416/100793 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (35264/1713481 : ℚ) ≤ (10016/244783 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((10016/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (35264/1713481 : ℚ) ≤ (2416/100793 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2416/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q43_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (8000/244783 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q43) (γnew := (8000/244783 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (10016/244783 : ℚ) else (520/14399 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10016/244783 : ℚ); norm_num
    · show (0 : ℚ) < (520/14399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (10016/244783 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q43_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (520/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q43_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (8000/244783 : ℚ) ≤ (10016/244783 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((10016/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (8000/244783 : ℚ) ≤ (520/14399 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((520/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q43_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (12680/3326169 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q43) (γnew := (12680/3326169 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1600/100793 : ℚ) else if p = 7 then (28300/4276503 : ℚ) else (9596/2116653 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (1600/100793 : ℚ); norm_num
    · show (0 : ℚ) < (28300/4276503 : ℚ); norm_num
    · show (0 : ℚ) < (9596/2116653 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (1600/100793 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q43_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (28300/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q43_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (9596/2116653 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q43_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (12680/3326169 : ℚ) ≤ (1600/100793 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((1600/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (12680/3326169 : ℚ) ≤ (28300/4276503 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((28300/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (12680/3326169 : ℚ) ≤ (9596/2116653 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((9596/2116653 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    have h11v : e' 11 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q43]
  · exact he

theorem w18gap_A1_7_11_17_q43_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (14528/11994367 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q43) (γnew := (14528/11994367 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (35264/1713481 : ℚ) else if p = 7 then (2944/734349 : ℚ) else (9596/2116653 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (35264/1713481 : ℚ); norm_num
    · show (0 : ℚ) < (2944/734349 : ℚ); norm_num
    · show (0 : ℚ) < (9596/2116653 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (35264/1713481 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q43_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2944/734349 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q43_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (9596/2116653 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q43_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (14528/11994367 : ℚ) ≤ (35264/1713481 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((35264/1713481 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (14528/11994367 : ℚ) ≤ (2944/734349 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((2944/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (14528/11994367 : ℚ) ≤ (9596/2116653 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((9596/2116653 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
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
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q43]
  · exact he

theorem w18gap_A1_7_11_17_q43_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (26560/8077839 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q43) (γnew := (26560/8077839 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (8000/244783 : ℚ) else if p = 11 then (2944/734349 : ℚ) else (28300/4276503 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (8000/244783 : ℚ); norm_num
    · show (0 : ℚ) < (2944/734349 : ℚ); norm_num
    · show (0 : ℚ) < (28300/4276503 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (8000/244783 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q43_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (2944/734349 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q43_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (28300/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q43_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (26560/8077839 : ℚ) ≤ (8000/244783 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((8000/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (26560/8077839 : ℚ) ≤ (2944/734349 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((2944/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (26560/8077839 : ℚ) ≤ (28300/4276503 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((28300/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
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
    rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q43]
  · exact he

theorem w18gap_A1_7_11_17_q43_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (21440/1713481 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q43) (γnew := (21440/1713481 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (8000/244783 : ℚ) else if p = 11 then (35264/1713481 : ℚ) else (1600/100793 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (8000/244783 : ℚ); norm_num
    · show (0 : ℚ) < (35264/1713481 : ℚ); norm_num
    · show (0 : ℚ) < (1600/100793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (8000/244783 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q43_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (35264/1713481 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q43_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (1600/100793 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q43_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (21440/1713481 : ℚ) ≤ (8000/244783 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((8000/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (21440/1713481 : ℚ) ≤ (35264/1713481 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((35264/1713481 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
    · show (21440/1713481 : ℚ) ≤ (1600/100793 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1600/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q43)); norm_num [w18delta_A1_7_11_17_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q43_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (21440/1713481 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q43_7_11_17 he

theorem w18capgap_A1_7_11_17_q43_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (26560/8077839 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q43_3_11_17 he

theorem w18capgap_A1_7_11_17_q43_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (14528/11994367 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q43_3_7_17 he

theorem w18capgap_A1_7_11_17_q43_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q43 ∨ 1 - w18delta_A1_7_11_17_q43 + (12680/3326169 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q43_3_7_11 he

theorem w18win_A1_7_11_17_q43 {M' : ℕ} (hq : Nat.Prime 43) (hqM' : ¬43 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((43 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (43 : ℚ) * (M' : ℚ))
    (hE52 : ((43 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (43 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 43 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q43) (γf := (fun p => if p = 3 then (21440/1713481 : ℚ) else if p = 7 then (26560/8077839 : ℚ) else if p = 11 then (14528/11994367 : ℚ) else (12680/3326169 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (21440/1713481 : ℚ); norm_num
    · show (0 : ℚ) < (26560/8077839 : ℚ); norm_num
    · show (0 : ℚ) < (14528/11994367 : ℚ); norm_num
    · show (0 : ℚ) < (12680/3326169 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q43_3 he
    · exact w18capgap_A1_7_11_17_q43_7 he
    · exact w18capgap_A1_7_11_17_q43_11 he
    · exact w18capgap_A1_7_11_17_q43_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q43_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q43_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q43_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q43_17 hv1 hv2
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

def w18delta_A1_7_13_17_q43 : ℚ := (505/17017 : ℚ)
theorem w18LBgt_A1_7_13_17_q43_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q43 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q43]

theorem w18LBgt_A1_7_13_17_q43_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q43 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q43_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q43 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q43_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q43 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q43_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q43 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q43]

theorem w18LBle_A1_7_13_17_q43_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q43 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q43_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q43 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q43_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q43 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q43_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (23888/1378377 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q43_3 hv1 hv2) hv
  have hγ : (23888/1378377 : ℚ) = w18delta_A1_7_13_17_q43 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q43_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (1104/119119 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q43_7 hv1 hv2) hv
  have hγ : (1104/119119 : ℚ) = w18delta_A1_7_13_17_q43 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q43_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (5256/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q43_13 hv1 hv2) hv
  have hγ : (5256/221221 : ℚ) = w18delta_A1_7_13_17_q43 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q43_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (7584/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q43) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q43_17 hv1 hv2) hv
  have hγ : (7584/289289 : ℚ) = w18delta_A1_7_13_17_q43 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q43]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q43_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (50528/9648639 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q43) (γnew := (50528/9648639 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1104/119119 : ℚ) else (23888/1378377 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1104/119119 : ℚ); norm_num
    · show (0 : ℚ) < (23888/1378377 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (1104/119119 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q43_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (23888/1378377 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (50528/9648639 : ℚ) ≤ (1104/119119 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((1104/119119 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (50528/9648639 : ℚ) ≤ (23888/1378377 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((23888/1378377 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q43]
  · exact he

theorem w18gap_A1_7_13_17_q43_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (68608/5972967 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q43) (γnew := (68608/5972967 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5256/221221 : ℚ) else (23888/1378377 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5256/221221 : ℚ); norm_num
    · show (0 : ℚ) < (23888/1378377 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (5256/221221 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q43_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (23888/1378377 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (68608/5972967 : ℚ) ≤ (5256/221221 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((5256/221221 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (68608/5972967 : ℚ) ≤ (23888/1378377 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((23888/1378377 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q43_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (36224/2603601 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q43) (γnew := (36224/2603601 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (7584/289289 : ℚ) else (23888/1378377 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7584/289289 : ℚ); norm_num
    · show (0 : ℚ) < (23888/1378377 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (7584/289289 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q43_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (23888/1378377 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q43_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (36224/2603601 : ℚ) ≤ (7584/289289 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((7584/289289 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (36224/2603601 : ℚ) ≤ (23888/1378377 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((23888/1378377 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q43_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (768/221221 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q43) (γnew := (768/221221 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (5256/221221 : ℚ) else (1104/119119 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5256/221221 : ℚ); norm_num
    · show (0 : ℚ) < (1104/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (5256/221221 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q43_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (1104/119119 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (768/221221 : ℚ) ≤ (5256/221221 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((5256/221221 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (768/221221 : ℚ) ≤ (1104/119119 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1104/119119 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q43]
  · exact he

theorem w18gap_A1_7_13_17_q43_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (11904/2025023 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q43) (γnew := (11904/2025023 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (7584/289289 : ℚ) else (1104/119119 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7584/289289 : ℚ); norm_num
    · show (0 : ℚ) < (1104/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (7584/289289 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q43_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (1104/119119 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q43_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (11904/2025023 : ℚ) ≤ (7584/289289 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((7584/289289 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (11904/2025023 : ℚ) ≤ (1104/119119 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1104/119119 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q43_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (76416/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q43) (γnew := (76416/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (7584/289289 : ℚ) else (5256/221221 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7584/289289 : ℚ); norm_num
    · show (0 : ℚ) < (5256/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (7584/289289 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q43_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (5256/221221 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q43_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (76416/3760757 : ℚ) ≤ (7584/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((7584/289289 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (76416/3760757 : ℚ) ≤ (5256/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((5256/221221 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q43_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (2944/1378377 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q43) (γnew := (2944/1378377 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (768/221221 : ℚ) else if p = 7 then (68608/5972967 : ℚ) else (50528/9648639 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (768/221221 : ℚ); norm_num
    · show (0 : ℚ) < (68608/5972967 : ℚ); norm_num
    · show (0 : ℚ) < (50528/9648639 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (768/221221 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q43_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (68608/5972967 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q43_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (50528/9648639 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q43_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2944/1378377 : ℚ) ≤ (768/221221 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((768/221221 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (2944/1378377 : ℚ) ≤ (68608/5972967 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((68608/5972967 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (2944/1378377 : ℚ) ≤ (50528/9648639 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((50528/9648639 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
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
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q43]
  · exact he

theorem w18gap_A1_7_13_17_q43_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (33920/18225207 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q43) (γnew := (33920/18225207 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (11904/2025023 : ℚ) else if p = 7 then (36224/2603601 : ℚ) else (50528/9648639 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (11904/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (36224/2603601 : ℚ); norm_num
    · show (0 : ℚ) < (50528/9648639 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (11904/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q43_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (36224/2603601 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q43_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (50528/9648639 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q43_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (33920/18225207 : ℚ) ≤ (11904/2025023 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((11904/2025023 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (33920/18225207 : ℚ) ≤ (36224/2603601 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((36224/2603601 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (33920/18225207 : ℚ) ≤ (50528/9648639 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((50528/9648639 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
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
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q43]
  · exact he

theorem w18gap_A1_7_13_17_q43_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (91264/11282271 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q43) (γnew := (91264/11282271 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (76416/3760757 : ℚ) else if p = 13 then (36224/2603601 : ℚ) else (68608/5972967 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (76416/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (36224/2603601 : ℚ); norm_num
    · show (0 : ℚ) < (68608/5972967 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (76416/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q43_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (36224/2603601 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q43_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (68608/5972967 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q43_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (91264/11282271 : ℚ) ≤ (76416/3760757 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((76416/3760757 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (91264/11282271 : ℚ) ≤ (36224/2603601 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((36224/2603601 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (91264/11282271 : ℚ) ≤ (68608/5972967 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((68608/5972967 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q43_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (384/3760757 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q43) (γnew := (384/3760757 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (76416/3760757 : ℚ) else if p = 13 then (11904/2025023 : ℚ) else (768/221221 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (76416/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (11904/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (768/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (76416/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q43_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (11904/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q43_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (768/221221 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q43_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q43_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q43_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (384/3760757 : ℚ) ≤ (76416/3760757 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((76416/3760757 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (384/3760757 : ℚ) ≤ (11904/2025023 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((11904/2025023 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
    · show (384/3760757 : ℚ) ≤ (768/221221 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((768/221221 : ℚ) + (1 - w18delta_A1_7_13_17_q43)); norm_num [w18delta_A1_7_13_17_q43]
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
    rw [h7v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q43]
  · exact he

theorem w18capgap_A1_7_13_17_q43_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (384/3760757 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q43_7_13_17 he

theorem w18capgap_A1_7_13_17_q43_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (91264/11282271 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q43_3_13_17 he

theorem w18capgap_A1_7_13_17_q43_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (33920/18225207 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q43_3_7_17 he

theorem w18capgap_A1_7_13_17_q43_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q43 ∨ 1 - w18delta_A1_7_13_17_q43 + (2944/1378377 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q43_3_7_13 he

theorem w18win_A1_7_13_17_q43 {M' : ℕ} (hq : Nat.Prime 43) (hqM' : ¬43 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((43 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (43 : ℚ) * (M' : ℚ))
    (hE52 : ((43 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (43 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 43 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q43) (γf := (fun p => if p = 3 then (384/3760757 : ℚ) else if p = 7 then (91264/11282271 : ℚ) else if p = 13 then (33920/18225207 : ℚ) else (2944/1378377 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q43]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (384/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (91264/11282271 : ℚ); norm_num
    · show (0 : ℚ) < (33920/18225207 : ℚ); norm_num
    · show (0 : ℚ) < (2944/1378377 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q43_3 he
    · exact w18capgap_A1_7_13_17_q43_7 he
    · exact w18capgap_A1_7_13_17_q43_13 he
    · exact w18capgap_A1_7_13_17_q43_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q43_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q43_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q43_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q43_17 hv1 hv2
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

def w18delta_A1_7_11_13_q47 : ℚ := (61/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q47_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q47 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q47]

theorem w18LBgt_A1_7_11_13_q47_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q47 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q47_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q47 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q47_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q47 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q47_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q47 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q47]

theorem w18LBle_A1_7_11_13_q47_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q47 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q47_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q47 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q47_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q47 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q47_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (646/27027 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q47_3 hv1 hv2) hv
  have hγ : (646/27027 : ℚ) = w18delta_A1_7_11_13_q47 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q47_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (284/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q47_7 hv1 hv2) hv
  have hγ : (284/7007 : ℚ) = w18delta_A1_7_11_13_q47 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q47_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (580/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q47_11 hv1 hv2) hv
  have hγ : (580/11011 : ℚ) = w18delta_A1_7_11_13_q47 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q47_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (716/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q47_13 hv1 hv2) hv
  have hγ : (716/13013 : ℚ) = w18delta_A1_7_11_13_q47 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q47_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (268/63063 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q47) (γnew := (268/63063 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (284/7007 : ℚ) else (646/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (284/7007 : ℚ); norm_num
    · show (0 : ℚ) < (646/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (284/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q47_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (646/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (268/63063 : ℚ) ≤ (284/7007 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((284/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (268/63063 : ℚ) ≤ (646/27027 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((646/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q47]
  · exact he

theorem w18gap_A1_7_11_13_q47_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (1580/99099 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q47) (γnew := (1580/99099 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (580/11011 : ℚ) else (646/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (580/11011 : ℚ); norm_num
    · show (0 : ℚ) < (646/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (580/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q47_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (646/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1580/99099 : ℚ) ≤ (580/11011 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((580/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (1580/99099 : ℚ) ≤ (646/27027 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((646/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q47_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (164/9009 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q47) (γnew := (164/9009 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (716/13013 : ℚ) else (646/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (716/13013 : ℚ); norm_num
    · show (0 : ℚ) < (646/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (716/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q47_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (646/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (164/9009 : ℚ) ≤ (716/13013 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((716/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (164/9009 : ℚ) ≤ (646/27027 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((646/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q47_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (2500/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q47) (γnew := (2500/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (580/11011 : ℚ) else (284/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (580/11011 : ℚ); norm_num
    · show (0 : ℚ) < (284/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (580/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q47_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (284/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2500/77077 : ℚ) ≤ (580/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((580/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (2500/77077 : ℚ) ≤ (284/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((284/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q47_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (452/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q47) (γnew := (452/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (716/13013 : ℚ) else (284/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (716/13013 : ℚ); norm_num
    · show (0 : ℚ) < (284/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (716/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q47_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (284/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (452/13013 : ℚ) ≤ (716/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((716/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (452/13013 : ℚ) ≤ (284/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((284/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q47_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (6700/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q47) (γnew := (6700/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (716/13013 : ℚ) else (580/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (716/13013 : ℚ); norm_num
    · show (0 : ℚ) < (580/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (716/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q47_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (580/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q47_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6700/143143 : ℚ) ≤ (716/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((716/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (6700/143143 : ℚ) ≤ (580/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((580/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q47_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (3860/1090089 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q47) (γnew := (3860/1090089 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2500/77077 : ℚ) else if p = 7 then (1580/99099 : ℚ) else (268/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2500/77077 : ℚ); norm_num
    · show (0 : ℚ) < (1580/99099 : ℚ); norm_num
    · show (0 : ℚ) < (268/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (2500/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q47_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (1580/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q47_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (268/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q47_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3860/1090089 : ℚ) ≤ (2500/77077 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2500/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (3860/1090089 : ℚ) ≤ (1580/99099 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1580/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (3860/1090089 : ℚ) ≤ (268/63063 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((268/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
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
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q47]
  · exact he

theorem w18gap_A1_7_11_13_q47_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (348/91091 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q47) (γnew := (348/91091 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (452/13013 : ℚ) else if p = 7 then (164/9009 : ℚ) else (268/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (452/13013 : ℚ); norm_num
    · show (0 : ℚ) < (164/9009 : ℚ); norm_num
    · show (0 : ℚ) < (268/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (452/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q47_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (164/9009 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q47_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (268/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q47_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (348/91091 : ℚ) ≤ (452/13013 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((452/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (348/91091 : ℚ) ≤ (164/9009 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((164/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (348/91091 : ℚ) ≤ (268/63063 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((268/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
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
    rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_11_13_q47]
  · exact he

theorem w18gap_A1_7_11_13_q47_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (340/33033 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q47) (γnew := (340/33033 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6700/143143 : ℚ) else if p = 11 then (164/9009 : ℚ) else (1580/99099 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6700/143143 : ℚ); norm_num
    · show (0 : ℚ) < (164/9009 : ℚ); norm_num
    · show (0 : ℚ) < (1580/99099 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (6700/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q47_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (164/9009 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q47_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (1580/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q47_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (340/33033 : ℚ) ≤ (6700/143143 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((6700/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (340/33033 : ℚ) ≤ (164/9009 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((164/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (340/33033 : ℚ) ≤ (1580/99099 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1580/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q47_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (3820/143143 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q47) (γnew := (3820/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (6700/143143 : ℚ) else if p = 11 then (452/13013 : ℚ) else (2500/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6700/143143 : ℚ); norm_num
    · show (0 : ℚ) < (452/13013 : ℚ); norm_num
    · show (0 : ℚ) < (2500/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (6700/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q47_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (452/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q47_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (2500/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q47_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3820/143143 : ℚ) ≤ (6700/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((6700/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (3820/143143 : ℚ) ≤ (452/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((452/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
    · show (3820/143143 : ℚ) ≤ (2500/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2500/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q47)); norm_num [w18delta_A1_7_11_13_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q47_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (3820/143143 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q47_7_11_13 he

theorem w18capgap_A1_7_11_13_q47_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (340/33033 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q47_3_11_13 he

theorem w18capgap_A1_7_11_13_q47_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (348/91091 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q47_3_7_13 he

theorem w18capgap_A1_7_11_13_q47_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q47 ∨ 1 - w18delta_A1_7_11_13_q47 + (3860/1090089 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q47_3_7_11 he

theorem w18win_A1_7_11_13_q47 {M' : ℕ} (hq : Nat.Prime 47) (hqM' : ¬47 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((47 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (47 : ℚ) * (M' : ℚ))
    (hE52 : ((47 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (47 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 47 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q47) (γf := (fun p => if p = 3 then (3820/143143 : ℚ) else if p = 7 then (340/33033 : ℚ) else if p = 11 then (348/91091 : ℚ) else (3860/1090089 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (3820/143143 : ℚ); norm_num
    · show (0 : ℚ) < (340/33033 : ℚ); norm_num
    · show (0 : ℚ) < (348/91091 : ℚ); norm_num
    · show (0 : ℚ) < (3860/1090089 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q47_3 he
    · exact w18capgap_A1_7_11_13_q47_7 he
    · exact w18capgap_A1_7_11_13_q47_11 he
    · exact w18capgap_A1_7_11_13_q47_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q47_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q47_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q47_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q47_13 hv1 hv2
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

def w18delta_A1_7_11_17_q47 : ℚ := (167/3927 : ℚ)
theorem w18LBgt_A1_7_11_17_q47_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q47 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q47]

theorem w18LBgt_A1_7_11_17_q47_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q47 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q47_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q47 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q47_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q47 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q47_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q47 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q47]

theorem w18LBle_A1_7_11_17_q47_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q47 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q47_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q47 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q47_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q47 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q47_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (194/35343 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q47_3 hv1 hv2) hv
  have hγ : (194/35343 : ℚ) = w18delta_A1_7_11_17_q47 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q47_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (608/27489 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q47_7 hv1 hv2) hv
  have hγ : (608/27489 : ℚ) = w18delta_A1_7_11_17_q47 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q47_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (1480/43197 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q47_11 hv1 hv2) hv
  have hγ : (1480/43197 : ℚ) = w18delta_A1_7_11_17_q47 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q47_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (2608/66759 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q47_17 hv1 hv2) hv
  have hγ : (2608/66759 : ℚ) = w18delta_A1_7_11_17_q47 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q47_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (172/64141 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q47) (γnew := (172/64141 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (608/27489 : ℚ) else (194/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (608/27489 : ℚ); norm_num
    · show (0 : ℚ) < (194/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (608/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q47_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (194/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (172/64141 : ℚ) ≤ (608/27489 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((608/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (172/64141 : ℚ) ≤ (194/35343 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((194/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q47]
  · exact he

theorem w18gap_A1_7_11_17_q47_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (20380/4276503 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q47) (γnew := (20380/4276503 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1480/43197 : ℚ) else (194/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1480/43197 : ℚ); norm_num
    · show (0 : ℚ) < (194/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (1480/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q47_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (194/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (20380/4276503 : ℚ) ≤ (1480/43197 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1480/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (20380/4276503 : ℚ) ≤ (194/35343 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((194/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q47]
  · exact he

theorem w18gap_A1_7_11_17_q47_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (48/22253 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q47) (γnew := (48/22253 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2608/66759 : ℚ) else (194/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2608/66759 : ℚ); norm_num
    · show (0 : ℚ) < (194/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (2608/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q47_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (194/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (48/22253 : ℚ) ≤ (2608/66759 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2608/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (48/22253 : ℚ) ≤ (194/35343 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((194/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h17v] <;> norm_num [w18delta_A1_7_11_17_q47]
  · exact he

theorem w18gap_A1_7_11_17_q47_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (4240/302379 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q47) (γnew := (4240/302379 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1480/43197 : ℚ) else (608/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1480/43197 : ℚ); norm_num
    · show (0 : ℚ) < (608/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (1480/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q47_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (608/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4240/302379 : ℚ) ≤ (1480/43197 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1480/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (4240/302379 : ℚ) ≤ (608/27489 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((608/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q47_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (8752/467313 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q47) (γnew := (8752/467313 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2608/66759 : ℚ) else (608/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2608/66759 : ℚ); norm_num
    · show (0 : ℚ) < (608/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (2608/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q47_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (608/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (8752/467313 : ℚ) ≤ (2608/66759 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2608/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (8752/467313 : ℚ) ≤ (608/27489 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((608/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q47_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (22640/734349 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q47) (γnew := (22640/734349 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (2608/66759 : ℚ) else (1480/43197 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2608/66759 : ℚ); norm_num
    · show (0 : ℚ) < (1480/43197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (2608/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q47_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (1480/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q47_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (22640/734349 : ℚ) ≤ (2608/66759 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((2608/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (22640/734349 : ℚ) ≤ (1480/43197 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1480/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q47_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (6520/3326169 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q47) (γnew := (6520/3326169 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4240/302379 : ℚ) else if p = 7 then (20380/4276503 : ℚ) else (172/64141 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (4240/302379 : ℚ); norm_num
    · show (0 : ℚ) < (20380/4276503 : ℚ); norm_num
    · show (0 : ℚ) < (172/64141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (4240/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q47_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (20380/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q47_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (172/64141 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q47_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6520/3326169 : ℚ) ≤ (4240/302379 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((4240/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (6520/3326169 : ℚ) ≤ (20380/4276503 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((20380/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (6520/3326169 : ℚ) ≤ (172/64141 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((172/64141 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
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
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q47]
  · exact he

theorem w18gap_A1_7_11_17_q47_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (40240/22898337 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q47) (γnew := (40240/22898337 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (8752/467313 : ℚ) else if p = 7 then (48/22253 : ℚ) else (172/64141 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (8752/467313 : ℚ); norm_num
    · show (0 : ℚ) < (48/22253 : ℚ); norm_num
    · show (0 : ℚ) < (172/64141 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (8752/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q47_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (48/22253 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q47_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (172/64141 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q47_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (40240/22898337 : ℚ) ≤ (8752/467313 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((8752/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (40240/22898337 : ℚ) ≤ (48/22253 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((48/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (40240/22898337 : ℚ) ≤ (172/64141 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((172/64141 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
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
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q47]
  · exact he

theorem w18gap_A1_7_11_17_q47_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (11600/8077839 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q47) (γnew := (11600/8077839 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (22640/734349 : ℚ) else if p = 11 then (48/22253 : ℚ) else (20380/4276503 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (22640/734349 : ℚ); norm_num
    · show (0 : ℚ) < (48/22253 : ℚ); norm_num
    · show (0 : ℚ) < (20380/4276503 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (22640/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q47_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (48/22253 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q47_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (20380/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q47_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (11600/8077839 : ℚ) ≤ (22640/734349 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((22640/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (11600/8077839 : ℚ) ≤ (48/22253 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((48/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (11600/8077839 : ℚ) ≤ (20380/4276503 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((20380/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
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
    rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q47]
  · exact he

theorem w18gap_A1_7_11_17_q47_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (54800/5140443 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q47) (γnew := (54800/5140443 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (22640/734349 : ℚ) else if p = 11 then (8752/467313 : ℚ) else (4240/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (22640/734349 : ℚ); norm_num
    · show (0 : ℚ) < (8752/467313 : ℚ); norm_num
    · show (0 : ℚ) < (4240/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (22640/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q47_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (8752/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q47_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (4240/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q47_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (54800/5140443 : ℚ) ≤ (22640/734349 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((22640/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (54800/5140443 : ℚ) ≤ (8752/467313 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((8752/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
    · show (54800/5140443 : ℚ) ≤ (4240/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4240/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q47)); norm_num [w18delta_A1_7_11_17_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q47_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (54800/5140443 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q47_7_11_17 he

theorem w18capgap_A1_7_11_17_q47_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (11600/8077839 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q47_3_11_17 he

theorem w18capgap_A1_7_11_17_q47_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (40240/22898337 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q47_3_7_17 he

theorem w18capgap_A1_7_11_17_q47_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q47 ∨ 1 - w18delta_A1_7_11_17_q47 + (6520/3326169 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q47_3_7_11 he

theorem w18win_A1_7_11_17_q47 {M' : ℕ} (hq : Nat.Prime 47) (hqM' : ¬47 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((47 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (47 : ℚ) * (M' : ℚ))
    (hE52 : ((47 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (47 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 47 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q47) (γf := (fun p => if p = 3 then (54800/5140443 : ℚ) else if p = 7 then (11600/8077839 : ℚ) else if p = 11 then (40240/22898337 : ℚ) else (6520/3326169 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 11 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (54800/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (11600/8077839 : ℚ); norm_num
    · show (0 : ℚ) < (40240/22898337 : ℚ); norm_num
    · show (0 : ℚ) < (6520/3326169 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q47_3 he
    · exact w18capgap_A1_7_11_17_q47_7 he
    · exact w18capgap_A1_7_11_17_q47_11 he
    · exact w18capgap_A1_7_11_17_q47_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q47_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q47_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q47_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q47_17 hv1 hv2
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

def w18delta_A1_7_13_17_q47 : ℚ := (43/1547 : ℚ)
theorem w18LBgt_A1_7_13_17_q47_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q47 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q47]

theorem w18LBgt_A1_7_13_17_q47_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q47 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q47_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q47 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q47_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q47 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q47_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q47 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q47]

theorem w18LBle_A1_7_13_17_q47_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q47 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q47_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q47 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q47_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q47 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q47_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (1936/125307 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q47_3 hv1 hv2) hv
  have hγ : (1936/125307 : ℚ) = w18delta_A1_7_13_17_q47 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q47_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (80/10829 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q47_7 hv1 hv2) hv
  have hγ : (80/10829 : ℚ) = w18delta_A1_7_13_17_q47 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q47_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (440/20111 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q47_13 hv1 hv2) hv
  have hγ : (440/20111 : ℚ) = w18delta_A1_7_13_17_q47 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q47_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (640/26299 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q47) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q47_17 hv1 hv2) hv
  have hγ : (640/26299 : ℚ) = w18delta_A1_7_13_17_q47 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q47]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q47_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (2944/877149 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q47) (γnew := (2944/877149 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 4 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (80/10829 : ℚ) else (1936/125307 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (80/10829 : ℚ); norm_num
    · show (0 : ℚ) < (1936/125307 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (80/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q47_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (1936/125307 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2944/877149 : ℚ) ≤ (80/10829 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((80/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (2944/877149 : ℚ) ≤ (1936/125307 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1936/125307 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q47]
  · exact he

theorem w18gap_A1_7_13_17_q47_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (5216/542997 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q47) (γnew := (5216/542997 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (440/20111 : ℚ) else (1936/125307 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (440/20111 : ℚ); norm_num
    · show (0 : ℚ) < (1936/125307 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (440/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q47_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (1936/125307 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (5216/542997 : ℚ) ≤ (440/20111 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((440/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (5216/542997 : ℚ) ≤ (1936/125307 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1936/125307 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q47_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (2848/236691 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q47) (γnew := (2848/236691 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (640/26299 : ℚ) else (1936/125307 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (640/26299 : ℚ); norm_num
    · show (0 : ℚ) < (1936/125307 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (640/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q47_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (1936/125307 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q47_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2848/236691 : ℚ) ≤ (640/26299 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((640/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (2848/236691 : ℚ) ≤ (1936/125307 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1936/125307 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q47_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (32/20111 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q47) (γnew := (32/20111 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (440/20111 : ℚ) else (80/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (440/20111 : ℚ); norm_num
    · show (0 : ℚ) < (80/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (440/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q47_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (80/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (32/20111 : ℚ) ≤ (440/20111 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((440/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (32/20111 : ℚ) ≤ (80/10829 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((80/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q47]
  · exact he

theorem w18gap_A1_7_13_17_q47_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (736/184093 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q47) (γnew := (736/184093 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (640/26299 : ℚ) else (80/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (640/26299 : ℚ); norm_num
    · show (0 : ℚ) < (80/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (640/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q47_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (80/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q47_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (736/184093 : ℚ) ≤ (640/26299 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((640/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (736/184093 : ℚ) ≤ (80/10829 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((80/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q47_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (6304/341887 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q47) (γnew := (6304/341887 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (640/26299 : ℚ) else (440/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (640/26299 : ℚ); norm_num
    · show (0 : ℚ) < (440/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (640/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q47_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (440/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q47_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6304/341887 : ℚ) ≤ (640/26299 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((640/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (6304/341887 : ℚ) ≤ (440/20111 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((440/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q47_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (32/125307 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q47) (γnew := (32/125307 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 5 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (32/20111 : ℚ) else if p = 7 then (5216/542997 : ℚ) else (2944/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (32/20111 : ℚ); norm_num
    · show (0 : ℚ) < (5216/542997 : ℚ); norm_num
    · show (0 : ℚ) < (2944/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (32/20111 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q47_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (5216/542997 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q47_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (2944/877149 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q47_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (32/125307 : ℚ) ≤ (32/20111 : ℚ) - (1 / (3 : ℚ) ^ (5 + 2)) * ((32/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (32/125307 : ℚ) ≤ (5216/542997 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((5216/542997 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (32/125307 : ℚ) ≤ (2944/877149 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((2944/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (5 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 ∨ e' 3 = 5 := by omega
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rcases hc3 with h3v|h3v|h3v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q47]
  · exact he

theorem w18gap_A1_7_13_17_q47_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (1888/710073 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q47) (γnew := (1888/710073 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (736/184093 : ℚ) else if p = 7 then (2848/236691 : ℚ) else (2944/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (736/184093 : ℚ); norm_num
    · show (0 : ℚ) < (2848/236691 : ℚ); norm_num
    · show (0 : ℚ) < (2944/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (736/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q47_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (2848/236691 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q47_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (2944/877149 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q47_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1888/710073 : ℚ) ≤ (736/184093 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((736/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (1888/710073 : ℚ) ≤ (2848/236691 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2848/236691 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (1888/710073 : ℚ) ≤ (2944/877149 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((2944/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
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
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q47]
  · exact he

theorem w18gap_A1_7_13_17_q47_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (6368/1025661 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q47) (γnew := (6368/1025661 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6304/341887 : ℚ) else if p = 13 then (2848/236691 : ℚ) else (5216/542997 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6304/341887 : ℚ); norm_num
    · show (0 : ℚ) < (2848/236691 : ℚ); norm_num
    · show (0 : ℚ) < (5216/542997 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (6304/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q47_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (2848/236691 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q47_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (5216/542997 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q47_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6368/1025661 : ℚ) ≤ (6304/341887 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((6304/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (6368/1025661 : ℚ) ≤ (2848/236691 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2848/236691 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (6368/1025661 : ℚ) ≤ (5216/542997 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((5216/542997 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q47_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (8096/5812079 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q47) (γnew := (8096/5812079 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (6304/341887 : ℚ) else if p = 13 then (736/184093 : ℚ) else (32/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6304/341887 : ℚ); norm_num
    · show (0 : ℚ) < (736/184093 : ℚ); norm_num
    · show (0 : ℚ) < (32/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (6304/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q47_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (736/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q47_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (32/20111 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q47_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q47_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q47_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (8096/5812079 : ℚ) ≤ (6304/341887 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((6304/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (8096/5812079 : ℚ) ≤ (736/184093 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((736/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
    · show (8096/5812079 : ℚ) ≤ (32/20111 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((32/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q47)); norm_num [w18delta_A1_7_13_17_q47]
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
    rw [h7v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q47]
  · exact he

theorem w18capgap_A1_7_13_17_q47_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (8096/5812079 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q47_7_13_17 he

theorem w18capgap_A1_7_13_17_q47_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (6368/1025661 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q47_3_13_17 he

theorem w18capgap_A1_7_13_17_q47_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (1888/710073 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q47_3_7_17 he

theorem w18capgap_A1_7_13_17_q47_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q47 ∨ 1 - w18delta_A1_7_13_17_q47 + (32/125307 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q47_3_7_13 he

theorem w18win_A1_7_13_17_q47 {M' : ℕ} (hq : Nat.Prime 47) (hqM' : ¬47 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((47 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (47 : ℚ) * (M' : ℚ))
    (hE52 : ((47 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (47 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 47 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q47) (γf := (fun p => if p = 3 then (8096/5812079 : ℚ) else if p = 7 then (6368/1025661 : ℚ) else if p = 13 then (1888/710073 : ℚ) else (32/125307 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q47]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (8096/5812079 : ℚ); norm_num
    · show (0 : ℚ) < (6368/1025661 : ℚ); norm_num
    · show (0 : ℚ) < (1888/710073 : ℚ); norm_num
    · show (0 : ℚ) < (32/125307 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q47_3 he
    · exact w18capgap_A1_7_13_17_q47_7 he
    · exact w18capgap_A1_7_13_17_q47_13 he
    · exact w18capgap_A1_7_13_17_q47_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q47_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q47_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q47_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q47_17 hv1 hv2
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
theorem w18_windowQ_betaA_q43_47 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) → (77 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    q ∈ ([43,47] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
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
  · -- q = 43
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (43 : ℚ) / ((43 : ℚ) + 1)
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
        exact hgr M 43 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q43 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q43 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q43 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
  · -- q = 47
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (47 : ℚ) / ((47 : ℚ) + 1)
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
        exact hgr M 47 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q47 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q47 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q47 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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