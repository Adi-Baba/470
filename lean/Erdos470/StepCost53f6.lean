import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaA_q53_61)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualA_f6` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualA_f6 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) →
      (77 : ℤ) ≤ slack (M * q) D


def w18delta_A1_7_11_13_q53 : ℚ := (529/9009 : ℚ)
theorem w18LBgt_A1_7_11_13_q53_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q53 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q53]

theorem w18LBgt_A1_7_11_13_q53_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q53 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q53_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q53 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q53_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q53 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q53_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q53 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q53]

theorem w18LBle_A1_7_11_13_q53_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q53 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q53_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q53 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q53_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q53 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q53_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (586/27027 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q53_3 hv1 hv2) hv
  have hγ : (586/27027 : ℚ) = w18delta_A1_7_11_13_q53 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q53_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (2416/63063 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q53_7 hv1 hv2) hv
  have hγ : (2416/63063 : ℚ) = w18delta_A1_7_11_13_q53 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q53_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (5000/99099 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q53_11 hv1 hv2) hv
  have hγ : (5000/99099 : ℚ) = w18delta_A1_7_11_13_q53 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q53_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (6184/117117 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q53_13 hv1 hv2) hv
  have hγ : (6184/117117 : ℚ) = w18delta_A1_7_11_13_q53 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q53_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (128/63063 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q53) (γnew := (128/63063 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2416/63063 : ℚ) else (586/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2416/63063 : ℚ); norm_num
    · show (0 : ℚ) < (586/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (2416/63063 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q53_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (586/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (128/63063 : ℚ) ≤ (2416/63063 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2416/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (128/63063 : ℚ) ≤ (586/27027 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((586/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q53]
  · exact he

theorem w18gap_A1_7_11_13_q53_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (1360/99099 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q53) (γnew := (1360/99099 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5000/99099 : ℚ) else (586/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5000/99099 : ℚ); norm_num
    · show (0 : ℚ) < (586/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (5000/99099 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q53_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (586/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1360/99099 : ℚ) ≤ (5000/99099 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((5000/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (1360/99099 : ℚ) ≤ (586/27027 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((586/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q53_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (16/1001 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q53) (γnew := (16/1001 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6184/117117 : ℚ) else (586/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6184/117117 : ℚ); norm_num
    · show (0 : ℚ) < (586/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (6184/117117 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q53_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (586/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (16/1001 : ℚ) ≤ (6184/117117 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((6184/117117 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (16/1001 : ℚ) ≤ (586/27027 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((586/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q53_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (20960/693693 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q53) (γnew := (20960/693693 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (5000/99099 : ℚ) else (2416/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5000/99099 : ℚ); norm_num
    · show (0 : ℚ) < (2416/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (5000/99099 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q53_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (2416/63063 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (20960/693693 : ℚ) ≤ (5000/99099 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((5000/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (20960/693693 : ℚ) ≤ (2416/63063 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((2416/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q53_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (544/16731 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q53) (γnew := (544/16731 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (6184/117117 : ℚ) else (2416/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6184/117117 : ℚ); norm_num
    · show (0 : ℚ) < (2416/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (6184/117117 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q53_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (2416/63063 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (544/16731 : ℚ) ≤ (6184/117117 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((6184/117117 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (544/16731 : ℚ) ≤ (2416/63063 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2416/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q53_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (57440/1288287 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q53) (γnew := (57440/1288287 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (6184/117117 : ℚ) else (5000/99099 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6184/117117 : ℚ); norm_num
    · show (0 : ℚ) < (5000/99099 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (6184/117117 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q53_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (5000/99099 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q53_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (57440/1288287 : ℚ) ≤ (6184/117117 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((6184/117117 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (57440/1288287 : ℚ) ≤ (5000/99099 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((5000/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q53_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (160/121121 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q53) (γnew := (160/121121 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (20960/693693 : ℚ) else if p = 7 then (1360/99099 : ℚ) else (128/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (20960/693693 : ℚ); norm_num
    · show (0 : ℚ) < (1360/99099 : ℚ); norm_num
    · show (0 : ℚ) < (128/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (20960/693693 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q53_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (1360/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q53_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (128/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q53_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (160/121121 : ℚ) ≤ (20960/693693 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((20960/693693 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (160/121121 : ℚ) ≤ (1360/99099 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1360/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (160/121121 : ℚ) ≤ (128/63063 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((128/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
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
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q53]
  · exact he

theorem w18gap_A1_7_11_13_q53_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (1312/819819 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q53) (γnew := (1312/819819 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (544/16731 : ℚ) else if p = 7 then (16/1001 : ℚ) else (128/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (544/16731 : ℚ); norm_num
    · show (0 : ℚ) < (16/1001 : ℚ); norm_num
    · show (0 : ℚ) < (128/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (544/16731 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q53_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (16/1001 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q53_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (128/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q53_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1312/819819 : ℚ) ≤ (544/16731 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((544/16731 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (1312/819819 : ℚ) ≤ (16/1001 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((16/1001 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (1312/819819 : ℚ) ≤ (128/63063 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((128/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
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
    rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_11_13_q53]
  · exact he

theorem w18gap_A1_7_11_13_q53_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (800/99099 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q53) (γnew := (800/99099 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (57440/1288287 : ℚ) else if p = 11 then (16/1001 : ℚ) else (1360/99099 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (57440/1288287 : ℚ); norm_num
    · show (0 : ℚ) < (16/1001 : ℚ); norm_num
    · show (0 : ℚ) < (1360/99099 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (57440/1288287 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q53_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (16/1001 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q53_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (1360/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q53_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (800/99099 : ℚ) ≤ (57440/1288287 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((57440/1288287 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (800/99099 : ℚ) ≤ (16/1001 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((16/1001 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (800/99099 : ℚ) ≤ (1360/99099 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1360/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q53_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (31520/1288287 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q53) (γnew := (31520/1288287 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (57440/1288287 : ℚ) else if p = 11 then (544/16731 : ℚ) else (20960/693693 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (57440/1288287 : ℚ); norm_num
    · show (0 : ℚ) < (544/16731 : ℚ); norm_num
    · show (0 : ℚ) < (20960/693693 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (57440/1288287 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q53_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (544/16731 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q53_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (20960/693693 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q53_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (31520/1288287 : ℚ) ≤ (57440/1288287 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((57440/1288287 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (31520/1288287 : ℚ) ≤ (544/16731 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((544/16731 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
    · show (31520/1288287 : ℚ) ≤ (20960/693693 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((20960/693693 : ℚ) + (1 - w18delta_A1_7_11_13_q53)); norm_num [w18delta_A1_7_11_13_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q53_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (31520/1288287 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q53_7_11_13 he

theorem w18capgap_A1_7_11_13_q53_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (800/99099 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q53_3_11_13 he

theorem w18capgap_A1_7_11_13_q53_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (1312/819819 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q53_3_7_13 he

theorem w18capgap_A1_7_11_13_q53_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q53 ∨ 1 - w18delta_A1_7_11_13_q53 + (160/121121 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q53_3_7_11 he

theorem w18win_A1_7_11_13_q53 {M' : ℕ} (hq : Nat.Prime 53) (hqM' : ¬53 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((53 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (53 : ℚ) * (M' : ℚ))
    (hE52 : ((53 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (53 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 53 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q53) (γf := (fun p => if p = 3 then (31520/1288287 : ℚ) else if p = 7 then (800/99099 : ℚ) else if p = 11 then (1312/819819 : ℚ) else (160/121121 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (31520/1288287 : ℚ); norm_num
    · show (0 : ℚ) < (800/99099 : ℚ); norm_num
    · show (0 : ℚ) < (1312/819819 : ℚ); norm_num
    · show (0 : ℚ) < (160/121121 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q53_3 he
    · exact w18capgap_A1_7_11_13_q53_7 he
    · exact w18capgap_A1_7_11_13_q53_11 he
    · exact w18capgap_A1_7_11_13_q53_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q53_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q53_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q53_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q53_13 hv1 hv2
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

def w18delta_A1_7_11_17_q53 : ℚ := (1423/35343 : ℚ)
theorem w18LBgt_A1_7_11_17_q53_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q53 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q53]

theorem w18LBgt_A1_7_11_17_q53_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q53 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q53_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q53 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q53_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q53 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q53_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q53 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q53]

theorem w18LBle_A1_7_11_17_q53_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q53 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q53_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q53 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q53_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q53 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q53_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (38/11781 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q53_3 hv1 hv2) hv
  have hγ : (38/11781 : ℚ) = w18delta_A1_7_11_17_q53 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q53_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (4912/247401 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q53_7 hv1 hv2) hv
  have hγ : (4912/247401 : ℚ) = w18delta_A1_7_11_17_q53 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q53_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (12440/388773 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q53_11 hv1 hv2) hv
  have hγ : (12440/388773 : ℚ) = w18delta_A1_7_11_17_q53 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q53_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (22112/600831 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q53_17 hv1 hv2) hv
  have hγ : (22112/600831 : ℚ) = w18delta_A1_7_11_17_q53 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q53_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (724/1731807 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q53) (γnew := (724/1731807 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4912/247401 : ℚ) else (38/11781 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4912/247401 : ℚ); norm_num
    · show (0 : ℚ) < (38/11781 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (4912/247401 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q53_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (38/11781 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (724/1731807 : ℚ) ≤ (4912/247401 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((4912/247401 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (724/1731807 : ℚ) ≤ (38/11781 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((38/11781 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q53]
  · exact he

theorem w18gap_A1_7_11_17_q53_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (10700/4276503 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q53) (γnew := (10700/4276503 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (12440/388773 : ℚ) else (38/11781 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (12440/388773 : ℚ); norm_num
    · show (0 : ℚ) < (38/11781 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (12440/388773 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q53_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (38/11781 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10700/4276503 : ℚ) ≤ (12440/388773 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((12440/388773 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (10700/4276503 : ℚ) ≤ (38/11781 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((38/11781 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q53]
  · exact he

theorem w18gap_A1_7_11_17_q53_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (30944/10214127 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q53) (γnew := (30944/10214127 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (22112/600831 : ℚ) else (38/11781 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (22112/600831 : ℚ); norm_num
    · show (0 : ℚ) < (38/11781 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (22112/600831 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q53_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (38/11781 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (30944/10214127 : ℚ) ≤ (22112/600831 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((22112/600831 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (30944/10214127 : ℚ) ≤ (38/11781 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((38/11781 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h17v] <;> norm_num [w18delta_A1_7_11_17_q53]
  · exact he

theorem w18gap_A1_7_11_17_q53_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (32000/2721411 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q53) (γnew := (32000/2721411 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (12440/388773 : ℚ) else (4912/247401 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (12440/388773 : ℚ); norm_num
    · show (0 : ℚ) < (4912/247401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (12440/388773 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q53_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (4912/247401 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (32000/2721411 : ℚ) ≤ (12440/388773 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((12440/388773 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (32000/2721411 : ℚ) ≤ (4912/247401 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4912/247401 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q53_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (69248/4205817 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q53) (γnew := (69248/4205817 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (22112/600831 : ℚ) else (4912/247401 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (22112/600831 : ℚ); norm_num
    · show (0 : ℚ) < (4912/247401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (22112/600831 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q53_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (4912/247401 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (69248/4205817 : ℚ) ≤ (22112/600831 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((22112/600831 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (69248/4205817 : ℚ) ≤ (4912/247401 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4912/247401 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q53_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (188800/6609141 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q53) (γnew := (188800/6609141 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (22112/600831 : ℚ) else (12440/388773 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (22112/600831 : ℚ); norm_num
    · show (0 : ℚ) < (12440/388773 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (22112/600831 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q53_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (12440/388773 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q53_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (188800/6609141 : ℚ) ≤ (22112/600831 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((22112/600831 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (188800/6609141 : ℚ) ≤ (12440/388773 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((12440/388773 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q53_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (812480/2305035117 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q53) (γnew := (812480/2305035117 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (32000/2721411 : ℚ) else if p = 7 then (10700/4276503 : ℚ) else (724/1731807 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (32000/2721411 : ℚ); norm_num
    · show (0 : ℚ) < (10700/4276503 : ℚ); norm_num
    · show (0 : ℚ) < (724/1731807 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (32000/2721411 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q53_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (10700/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q53_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (724/1731807 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q53_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (812480/2305035117 : ℚ) ≤ (32000/2721411 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((32000/2721411 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (812480/2305035117 : ℚ) ≤ (10700/4276503 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((10700/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (812480/2305035117 : ℚ) ≤ (724/1731807 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((724/1731807 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rcases hc11 with h11v|h11v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q53]
  · exact he

theorem w18gap_A1_7_11_17_q53_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (111424/500492223 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q53) (γnew := (111424/500492223 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (69248/4205817 : ℚ) else if p = 7 then (30944/10214127 : ℚ) else (724/1731807 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (69248/4205817 : ℚ); norm_num
    · show (0 : ℚ) < (30944/10214127 : ℚ); norm_num
    · show (0 : ℚ) < (724/1731807 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (69248/4205817 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q53_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (30944/10214127 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q53_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (724/1731807 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q53_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (111424/500492223 : ℚ) ≤ (69248/4205817 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((69248/4205817 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (111424/500492223 : ℚ) ≤ (30944/10214127 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((30944/10214127 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (111424/500492223 : ℚ) ≤ (724/1731807 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((724/1731807 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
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
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q53]
  · exact he

theorem w18gap_A1_7_11_17_q53_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (950080/411969789 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q53) (γnew := (950080/411969789 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (188800/6609141 : ℚ) else if p = 11 then (30944/10214127 : ℚ) else (10700/4276503 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (188800/6609141 : ℚ); norm_num
    · show (0 : ℚ) < (30944/10214127 : ℚ); norm_num
    · show (0 : ℚ) < (10700/4276503 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (188800/6609141 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q53_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (30944/10214127 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q53_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (10700/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q53_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (950080/411969789 : ℚ) ≤ (188800/6609141 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((188800/6609141 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (950080/411969789 : ℚ) ≤ (30944/10214127 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((30944/10214127 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (950080/411969789 : ℚ) ≤ (10700/4276503 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((10700/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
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
    rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q53]
  · exact he

theorem w18gap_A1_7_11_17_q53_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (388480/46263987 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q53) (γnew := (388480/46263987 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (188800/6609141 : ℚ) else if p = 11 then (69248/4205817 : ℚ) else (32000/2721411 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (188800/6609141 : ℚ); norm_num
    · show (0 : ℚ) < (69248/4205817 : ℚ); norm_num
    · show (0 : ℚ) < (32000/2721411 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (188800/6609141 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q53_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (69248/4205817 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q53_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (32000/2721411 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q53_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (388480/46263987 : ℚ) ≤ (188800/6609141 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((188800/6609141 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (388480/46263987 : ℚ) ≤ (69248/4205817 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((69248/4205817 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
    · show (388480/46263987 : ℚ) ≤ (32000/2721411 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((32000/2721411 : ℚ) + (1 - w18delta_A1_7_11_17_q53)); norm_num [w18delta_A1_7_11_17_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q53_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (388480/46263987 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q53_7_11_17 he

theorem w18capgap_A1_7_11_17_q53_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (950080/411969789 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q53_3_11_17 he

theorem w18capgap_A1_7_11_17_q53_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (111424/500492223 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q53_3_7_17 he

theorem w18capgap_A1_7_11_17_q53_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q53 ∨ 1 - w18delta_A1_7_11_17_q53 + (812480/2305035117 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q53_3_7_11 he

theorem w18win_A1_7_11_17_q53 {M' : ℕ} (hq : Nat.Prime 53) (hqM' : ¬53 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((53 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (53 : ℚ) * (M' : ℚ))
    (hE52 : ((53 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (53 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 53 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q53) (γf := (fun p => if p = 3 then (388480/46263987 : ℚ) else if p = 7 then (950080/411969789 : ℚ) else if p = 11 then (111424/500492223 : ℚ) else (812480/2305035117 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 11 then 2 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (388480/46263987 : ℚ); norm_num
    · show (0 : ℚ) < (950080/411969789 : ℚ); norm_num
    · show (0 : ℚ) < (111424/500492223 : ℚ); norm_num
    · show (0 : ℚ) < (812480/2305035117 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q53_3 he
    · exact w18capgap_A1_7_11_17_q53_7 he
    · exact w18capgap_A1_7_11_17_q53_11 he
    · exact w18capgap_A1_7_11_17_q53_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q53_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q53_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q53_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q53_17 hv1 hv2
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

def w18delta_A1_7_13_17_q53 : ℚ := (355/13923 : ℚ)
theorem w18LBgt_A1_7_13_17_q53_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q53 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q53]

theorem w18LBgt_A1_7_13_17_q53_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q53 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q53_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q53 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q53_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q53 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q53_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q53 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q53]

theorem w18LBle_A1_7_13_17_q53_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q53 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q53_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q53 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q53_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q53 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q53_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (1648/125307 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q53_3 hv1 hv2) hv
  have hγ : (1648/125307 : ℚ) = w18delta_A1_7_13_17_q53 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q53_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (496/97461 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q53_7 hv1 hv2) hv
  have hγ : (496/97461 : ℚ) = w18delta_A1_7_13_17_q53 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q53_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3544/180999 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q53_13 hv1 hv2) hv
  have hγ : (3544/180999 : ℚ) = w18delta_A1_7_13_17_q53 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q53_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (5216/236691 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q53) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q53_17 hv1 hv2) hv
  have hγ : (5216/236691 : ℚ) = w18delta_A1_7_13_17_q53 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q53]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q53_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (928/877149 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q53) (γnew := (928/877149 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 4 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (496/97461 : ℚ) else (1648/125307 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (496/97461 : ℚ); norm_num
    · show (0 : ℚ) < (1648/125307 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (496/97461 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q53_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (1648/125307 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (928/877149 : ℚ) ≤ (496/97461 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((496/97461 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (928/877149 : ℚ) ≤ (1648/125307 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1648/125307 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q53]
  · exact he

theorem w18gap_A1_7_13_17_q53_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3968/542997 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q53) (γnew := (3968/542997 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3544/180999 : ℚ) else (1648/125307 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3544/180999 : ℚ); norm_num
    · show (0 : ℚ) < (1648/125307 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3544/180999 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q53_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (1648/125307 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3968/542997 : ℚ) ≤ (3544/180999 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((3544/180999 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (3968/542997 : ℚ) ≤ (1648/125307 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1648/125307 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q53_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (256/26299 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q53) (γnew := (256/26299 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5216/236691 : ℚ) else (1648/125307 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5216/236691 : ℚ); norm_num
    · show (0 : ℚ) < (1648/125307 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (5216/236691 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q53_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (1648/125307 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q53_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (256/26299 : ℚ) ≤ (5216/236691 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((5216/236691 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (256/26299 : ℚ) ≤ (1648/125307 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1648/125307 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q53_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (76480/16470909 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q53) (γnew := (76480/16470909 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (3544/180999 : ℚ) else (496/97461 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3544/180999 : ℚ); norm_num
    · show (0 : ℚ) < (496/97461 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3544/180999 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q53_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (496/97461 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (76480/16470909 : ℚ) ≤ (3544/180999 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3544/180999 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (76480/16470909 : ℚ) ≤ (496/97461 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((496/97461 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q53]
  · exact he

theorem w18gap_A1_7_13_17_q53_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (2816/1656837 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q53) (γnew := (2816/1656837 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (5216/236691 : ℚ) else (496/97461 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5216/236691 : ℚ); norm_num
    · show (0 : ℚ) < (496/97461 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (5216/236691 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q53_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (496/97461 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q53_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2816/1656837 : ℚ) ≤ (5216/236691 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((5216/236691 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (2816/1656837 : ℚ) ≤ (496/97461 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((496/97461 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q53]
  · exact he

theorem w18gap_A1_7_13_17_q53_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (49664/3076983 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q53) (γnew := (49664/3076983 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (5216/236691 : ℚ) else (3544/180999 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5216/236691 : ℚ); norm_num
    · show (0 : ℚ) < (3544/180999 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (5216/236691 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q53_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3544/180999 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q53_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (49664/3076983 : ℚ) ≤ (5216/236691 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((5216/236691 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (49664/3076983 : ℚ) ≤ (3544/180999 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3544/180999 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q53_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (10112/16470909 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q53) (γnew := (10112/16470909 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (76480/16470909 : ℚ) else if p = 7 then (3968/542997 : ℚ) else (928/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (76480/16470909 : ℚ); norm_num
    · show (0 : ℚ) < (3968/542997 : ℚ); norm_num
    · show (0 : ℚ) < (928/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (76480/16470909 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q53_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3968/542997 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q53_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (928/877149 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q53_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10112/16470909 : ℚ) ≤ (76480/16470909 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((76480/16470909 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (10112/16470909 : ℚ) ≤ (3968/542997 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3968/542997 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (10112/16470909 : ℚ) ≤ (928/877149 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((928/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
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
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q53]
  · exact he

theorem w18gap_A1_7_13_17_q53_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (256/710073 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q53) (γnew := (256/710073 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 5 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2816/1656837 : ℚ) else if p = 7 then (256/26299 : ℚ) else (928/877149 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2816/1656837 : ℚ); norm_num
    · show (0 : ℚ) < (256/26299 : ℚ); norm_num
    · show (0 : ℚ) < (928/877149 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (2816/1656837 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q53_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (256/26299 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q53_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (928/877149 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q53_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (256/710073 : ℚ) ≤ (2816/1656837 : ℚ) - (1 / (3 : ℚ) ^ (5 + 2)) * ((2816/1656837 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (256/710073 : ℚ) ≤ (256/26299 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((256/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (256/710073 : ℚ) ≤ (928/877149 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((928/877149 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (5 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 ∨ e' 3 = 5 := by omega
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rcases hc3 with h3v|h3v|h3v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q53]
  · exact he

theorem w18gap_A1_7_13_17_q53_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (12032/3076983 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q53) (γnew := (12032/3076983 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (49664/3076983 : ℚ) else if p = 13 then (256/26299 : ℚ) else (3968/542997 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (49664/3076983 : ℚ); norm_num
    · show (0 : ℚ) < (256/26299 : ℚ); norm_num
    · show (0 : ℚ) < (3968/542997 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (49664/3076983 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q53_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (256/26299 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q53_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (3968/542997 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q53_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (12032/3076983 : ℚ) ≤ (49664/3076983 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((49664/3076983 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (12032/3076983 : ℚ) ≤ (256/26299 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((256/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (12032/3076983 : ℚ) ≤ (3968/542997 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3968/542997 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q53_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (351488/280005453 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q53) (γnew := (351488/280005453 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (49664/3076983 : ℚ) else if p = 13 then (2816/1656837 : ℚ) else (76480/16470909 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (49664/3076983 : ℚ); norm_num
    · show (0 : ℚ) < (2816/1656837 : ℚ); norm_num
    · show (0 : ℚ) < (76480/16470909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (49664/3076983 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q53_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (2816/1656837 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q53_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (76480/16470909 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q53_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q53_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q53_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (351488/280005453 : ℚ) ≤ (49664/3076983 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((49664/3076983 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (351488/280005453 : ℚ) ≤ (2816/1656837 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((2816/1656837 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
    · show (351488/280005453 : ℚ) ≤ (76480/16470909 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((76480/16470909 : ℚ) + (1 - w18delta_A1_7_13_17_q53)); norm_num [w18delta_A1_7_13_17_q53]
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
    rw [h7v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q53]
  · exact he

theorem w18capgap_A1_7_13_17_q53_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (351488/280005453 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q53_7_13_17 he

theorem w18capgap_A1_7_13_17_q53_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (12032/3076983 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q53_3_13_17 he

theorem w18capgap_A1_7_13_17_q53_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (256/710073 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q53_3_7_17 he

theorem w18capgap_A1_7_13_17_q53_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q53 ∨ 1 - w18delta_A1_7_13_17_q53 + (10112/16470909 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q53_3_7_13 he

theorem w18win_A1_7_13_17_q53 {M' : ℕ} (hq : Nat.Prime 53) (hqM' : ¬53 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((53 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (53 : ℚ) * (M' : ℚ))
    (hE52 : ((53 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (53 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 53 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q53) (γf := (fun p => if p = 3 then (351488/280005453 : ℚ) else if p = 7 then (12032/3076983 : ℚ) else if p = 13 then (256/710073 : ℚ) else (10112/16470909 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 13 then 2 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q53]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (351488/280005453 : ℚ); norm_num
    · show (0 : ℚ) < (12032/3076983 : ℚ); norm_num
    · show (0 : ℚ) < (256/710073 : ℚ); norm_num
    · show (0 : ℚ) < (10112/16470909 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q53_3 he
    · exact w18capgap_A1_7_13_17_q53_7 he
    · exact w18capgap_A1_7_13_17_q53_13 he
    · exact w18capgap_A1_7_13_17_q53_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q53_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q53_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q53_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q53_17 hv1 hv2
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

def w18delta_A1_7_11_13_q59 : ℚ := (57/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q59_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q59 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q59]

theorem w18LBgt_A1_7_11_13_q59_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q59 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q59_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q59 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q59_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q59 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q59_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q59 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q59]

theorem w18LBle_A1_7_11_13_q59_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q59 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q59_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q59 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q59_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q59 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q59_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (538/27027 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q59_3 hv1 hv2) hv
  have hγ : (538/27027 : ℚ) = w18delta_A1_7_11_13_q59 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q59_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (256/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q59_7 hv1 hv2) hv
  have hγ : (256/7007 : ℚ) = w18delta_A1_7_11_13_q59 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q59_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (536/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q59_11 hv1 hv2) hv
  have hγ : (536/11011 : ℚ) = w18delta_A1_7_11_13_q59 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q59_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (664/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q59_13 hv1 hv2) hv
  have hγ : (664/13013 : ℚ) = w18delta_A1_7_11_13_q59 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q59_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/63063 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q59) (γnew := (16/63063 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (256/7007 : ℚ) else (538/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (256/7007 : ℚ); norm_num
    · show (0 : ℚ) < (538/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (256/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q59_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (538/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (16/63063 : ℚ) ≤ (256/7007 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((256/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (16/63063 : ℚ) ≤ (538/27027 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((538/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q59]
  · exact he

theorem w18gap_A1_7_11_13_q59_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (1184/99099 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q59) (γnew := (1184/99099 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (536/11011 : ℚ) else (538/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (536/11011 : ℚ); norm_num
    · show (0 : ℚ) < (538/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (536/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q59_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (538/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1184/99099 : ℚ) ≤ (536/11011 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((536/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (1184/99099 : ℚ) ≤ (538/27027 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((538/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q59_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (128/9009 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q59) (γnew := (128/9009 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (664/13013 : ℚ) else (538/27027 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (664/13013 : ℚ); norm_num
    · show (0 : ℚ) < (538/27027 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (664/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q59_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (538/27027 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (128/9009 : ℚ) ≤ (664/13013 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((664/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (128/9009 : ℚ) ≤ (538/27027 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((538/27027 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q59_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (2192/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q59) (γnew := (2192/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (536/11011 : ℚ) else (256/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (536/11011 : ℚ); norm_num
    · show (0 : ℚ) < (256/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (536/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q59_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (256/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2192/77077 : ℚ) ≤ (536/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((536/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (2192/77077 : ℚ) ≤ (256/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((256/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q59_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (400/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q59) (γnew := (400/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (664/13013 : ℚ) else (256/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (664/13013 : ℚ); norm_num
    · show (0 : ℚ) < (256/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (664/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q59_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (256/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (400/13013 : ℚ) ≤ (664/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((664/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (400/13013 : ℚ) ≤ (256/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((256/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q59_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (6128/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q59) (γnew := (6128/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (664/13013 : ℚ) else (536/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (664/13013 : ℚ); norm_num
    · show (0 : ℚ) < (536/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (664/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q59_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (536/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q59_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6128/143143 : ℚ) ≤ (664/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((664/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (6128/143143 : ℚ) ≤ (536/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((536/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q59_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (5296/27978951 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q59) (γnew := (5296/27978951 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2192/77077 : ℚ) else if p = 7 then (1184/99099 : ℚ) else (16/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (2192/77077 : ℚ); norm_num
    · show (0 : ℚ) < (1184/99099 : ℚ); norm_num
    · show (0 : ℚ) < (16/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (2192/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q59_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (1184/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q59_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q59_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5296/27978951 : ℚ) ≤ (2192/77077 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2192/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (5296/27978951 : ℚ) ≤ (1184/99099 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1184/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (5296/27978951 : ℚ) ≤ (16/63063 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((16/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc11 with h11v|h11v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_13_q59]
  · exact he

theorem w18gap_A1_7_11_13_q59_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/72501 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q59) (γnew := (16/72501 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (400/13013 : ℚ) else if p = 7 then (128/9009 : ℚ) else (16/63063 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (400/13013 : ℚ); norm_num
    · show (0 : ℚ) < (128/9009 : ℚ); norm_num
    · show (0 : ℚ) < (16/63063 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (400/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q59_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (128/9009 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q59_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/63063 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q59_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (16/72501 : ℚ) ≤ (400/13013 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((400/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (16/72501 : ℚ) ≤ (128/9009 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((128/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (16/72501 : ℚ) ≤ (16/63063 : ℚ) - (1 / (13 : ℚ) ^ (2 + 2)) * ((16/63063 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (2 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 := by omega
    rcases hc13 with h13v|h13v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_11_13_q59]
  · exact he

theorem w18gap_A1_7_11_13_q59_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/2541 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q59) (γnew := (16/2541 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6128/143143 : ℚ) else if p = 11 then (128/9009 : ℚ) else (1184/99099 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6128/143143 : ℚ); norm_num
    · show (0 : ℚ) < (128/9009 : ℚ); norm_num
    · show (0 : ℚ) < (1184/99099 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (6128/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q59_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (128/9009 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q59_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (1184/99099 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q59_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (16/2541 : ℚ) ≤ (6128/143143 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((6128/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (16/2541 : ℚ) ≤ (128/9009 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((128/9009 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (16/2541 : ℚ) ≤ (1184/99099 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1184/99099 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q59_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (464/20449 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q59) (γnew := (464/20449 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (6128/143143 : ℚ) else if p = 11 then (400/13013 : ℚ) else (2192/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6128/143143 : ℚ); norm_num
    · show (0 : ℚ) < (400/13013 : ℚ); norm_num
    · show (0 : ℚ) < (2192/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (6128/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q59_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (400/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q59_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (2192/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q59_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (464/20449 : ℚ) ≤ (6128/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((6128/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (464/20449 : ℚ) ≤ (400/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((400/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
    · show (464/20449 : ℚ) ≤ (2192/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2192/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q59)); norm_num [w18delta_A1_7_11_13_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q59_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (464/20449 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q59_7_11_13 he

theorem w18capgap_A1_7_11_13_q59_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/2541 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q59_3_11_13 he

theorem w18capgap_A1_7_11_13_q59_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (16/72501 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q59_3_7_13 he

theorem w18capgap_A1_7_11_13_q59_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q59 ∨ 1 - w18delta_A1_7_11_13_q59 + (5296/27978951 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q59_3_7_11 he

theorem w18win_A1_7_11_13_q59 {M' : ℕ} (hq : Nat.Prime 59) (hqM' : ¬59 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((59 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (59 : ℚ) * (M' : ℚ))
    (hE52 : ((59 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (59 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 59 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q59) (γf := (fun p => if p = 3 then (464/20449 : ℚ) else if p = 7 then (16/2541 : ℚ) else if p = 11 then (16/72501 : ℚ) else (5296/27978951 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 2 else 2)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (464/20449 : ℚ); norm_num
    · show (0 : ℚ) < (16/2541 : ℚ); norm_num
    · show (0 : ℚ) < (16/72501 : ℚ); norm_num
    · show (0 : ℚ) < (5296/27978951 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q59_3 he
    · exact w18capgap_A1_7_11_13_q59_7 he
    · exact w18capgap_A1_7_11_13_q59_11 he
    · exact w18capgap_A1_7_11_13_q59_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q59_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q59_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q59_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q59_13 hv1 hv2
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

def w18delta_A1_7_11_17_q59 : ℚ := (151/3927 : ℚ)
theorem w18LBgt_A1_7_11_17_q59_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q59 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q59]

theorem w18LBgt_A1_7_11_17_q59_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q59 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q59_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q59 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q59_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q59 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q59_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q59 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q59]

theorem w18LBle_A1_7_11_17_q59_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q59 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q59_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q59 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q59_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q59 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q59_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (50/35343 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q59_3 hv1 hv2) hv
  have hγ : (50/35343 : ℚ) = w18delta_A1_7_11_17_q59 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q59_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (496/27489 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q59_7 hv1 hv2) hv
  have hγ : (496/27489 : ℚ) = w18delta_A1_7_11_17_q59 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q59_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (1304/43197 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q59_11 hv1 hv2) hv
  have hγ : (1304/43197 : ℚ) = w18delta_A1_7_11_17_q59 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q59_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2336/66759 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q59_17 hv1 hv2) hv
  have hγ : (2336/66759 : ℚ) = w18delta_A1_7_11_17_q59 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q59_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (4096/4040883 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q59) (γnew := (4096/4040883 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (496/27489 : ℚ) else (50/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (496/27489 : ℚ); norm_num
    · show (0 : ℚ) < (50/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (496/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q59_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (50/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4096/4040883 : ℚ) ≤ (496/27489 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((496/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (4096/4040883 : ℚ) ≤ (50/35343 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((50/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q59]
  · exact he

theorem w18gap_A1_7_11_17_q59_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2956/4276503 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q59) (γnew := (2956/4276503 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1304/43197 : ℚ) else (50/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1304/43197 : ℚ); norm_num
    · show (0 : ℚ) < (50/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (1304/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q59_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (50/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2956/4276503 : ℚ) ≤ (1304/43197 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1304/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (2956/4276503 : ℚ) ≤ (50/35343 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((50/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc11 with h11v|h11v <;> rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q59]
  · exact he

theorem w18gap_A1_7_11_17_q59_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (12448/10214127 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q59) (γnew := (12448/10214127 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2336/66759 : ℚ) else (50/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2336/66759 : ℚ); norm_num
    · show (0 : ℚ) < (50/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2336/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q59_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (50/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (12448/10214127 : ℚ) ≤ (2336/66759 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2336/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (12448/10214127 : ℚ) ≤ (50/35343 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((50/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h17v] <;> norm_num [w18delta_A1_7_11_17_q59]
  · exact he

theorem w18gap_A1_7_11_17_q59_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (3008/302379 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q59) (γnew := (3008/302379 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1304/43197 : ℚ) else (496/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1304/43197 : ℚ); norm_num
    · show (0 : ℚ) < (496/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (1304/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q59_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (496/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3008/302379 : ℚ) ≤ (1304/43197 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1304/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (3008/302379 : ℚ) ≤ (496/27489 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((496/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q59_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (6848/467313 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q59) (γnew := (6848/467313 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2336/66759 : ℚ) else (496/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2336/66759 : ℚ); norm_num
    · show (0 : ℚ) < (496/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2336/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q59_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (496/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6848/467313 : ℚ) ≤ (2336/66759 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2336/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (6848/467313 : ℚ) ≤ (496/27489 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((496/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q59_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (19648/734349 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q59) (γnew := (19648/734349 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (2336/66759 : ℚ) else (1304/43197 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2336/66759 : ℚ); norm_num
    · show (0 : ℚ) < (1304/43197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2336/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q59_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (1304/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q59_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (19648/734349 : ℚ) ≤ (2336/66759 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((2336/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (19648/734349 : ℚ) ≤ (1304/43197 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1304/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q59_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (20288/69849549 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q59) (γnew := (20288/69849549 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3008/302379 : ℚ) else if p = 7 then (2956/4276503 : ℚ) else (4096/4040883 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3008/302379 : ℚ); norm_num
    · show (0 : ℚ) < (2956/4276503 : ℚ); norm_num
    · show (0 : ℚ) < (4096/4040883 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (3008/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q59_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2956/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q59_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (4096/4040883 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q59_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (20288/69849549 : ℚ) ≤ (3008/302379 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((3008/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (20288/69849549 : ℚ) ≤ (2956/4276503 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((2956/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (20288/69849549 : ℚ) ≤ (4096/4040883 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((4096/4040883 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 ∨ e' 7 = 3 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v|h7v <;> rcases hc11 with h11v|h11v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q59]
  · exact he

theorem w18gap_A1_7_11_17_q59_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (954944/1167815187 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q59) (γnew := (954944/1167815187 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (6848/467313 : ℚ) else if p = 7 then (12448/10214127 : ℚ) else (4096/4040883 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (6848/467313 : ℚ); norm_num
    · show (0 : ℚ) < (12448/10214127 : ℚ); norm_num
    · show (0 : ℚ) < (4096/4040883 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (6848/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q59_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (12448/10214127 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q59_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (4096/4040883 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q59_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (954944/1167815187 : ℚ) ≤ (6848/467313 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((6848/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (954944/1167815187 : ℚ) ≤ (12448/10214127 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((12448/10214127 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (954944/1167815187 : ℚ) ≤ (4096/4040883 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((4096/4040883 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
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
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q59]
  · exact he

theorem w18gap_A1_7_11_17_q59_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (612224/1235909367 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q59) (γnew := (612224/1235909367 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (19648/734349 : ℚ) else if p = 11 then (12448/10214127 : ℚ) else (2956/4276503 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (19648/734349 : ℚ); norm_num
    · show (0 : ℚ) < (12448/10214127 : ℚ); norm_num
    · show (0 : ℚ) < (2956/4276503 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (19648/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q59_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (12448/10214127 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q59_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (2956/4276503 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q59_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (612224/1235909367 : ℚ) ≤ (19648/734349 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((19648/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (612224/1235909367 : ℚ) ≤ (12448/10214127 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((12448/10214127 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (612224/1235909367 : ℚ) ≤ (2956/4276503 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((2956/4276503 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rcases hc11 with h11v|h11v <;> rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q59]
  · exact he

theorem w18gap_A1_7_11_17_q59_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (33856/5140443 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q59) (γnew := (33856/5140443 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (19648/734349 : ℚ) else if p = 11 then (6848/467313 : ℚ) else (3008/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (19648/734349 : ℚ); norm_num
    · show (0 : ℚ) < (6848/467313 : ℚ); norm_num
    · show (0 : ℚ) < (3008/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (19648/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q59_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (6848/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q59_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (3008/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q59_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (33856/5140443 : ℚ) ≤ (19648/734349 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((19648/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (33856/5140443 : ℚ) ≤ (6848/467313 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((6848/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
    · show (33856/5140443 : ℚ) ≤ (3008/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3008/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q59)); norm_num [w18delta_A1_7_11_17_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q59_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (33856/5140443 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q59_7_11_17 he

theorem w18capgap_A1_7_11_17_q59_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (612224/1235909367 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q59_3_11_17 he

theorem w18capgap_A1_7_11_17_q59_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (954944/1167815187 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q59_3_7_17 he

theorem w18capgap_A1_7_11_17_q59_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q59 ∨ 1 - w18delta_A1_7_11_17_q59 + (20288/69849549 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q59_3_7_11 he

theorem w18win_A1_7_11_17_q59 {M' : ℕ} (hq : Nat.Prime 59) (hqM' : ¬59 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((59 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (59 : ℚ) * (M' : ℚ))
    (hE52 : ((59 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (59 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 59 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q59) (γf := (fun p => if p = 3 then (33856/5140443 : ℚ) else if p = 7 then (612224/1235909367 : ℚ) else if p = 11 then (954944/1167815187 : ℚ) else (20288/69849549 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 11 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (33856/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (612224/1235909367 : ℚ); norm_num
    · show (0 : ℚ) < (954944/1167815187 : ℚ); norm_num
    · show (0 : ℚ) < (20288/69849549 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q59_3 he
    · exact w18capgap_A1_7_11_17_q59_7 he
    · exact w18capgap_A1_7_11_17_q59_11 he
    · exact w18capgap_A1_7_11_17_q59_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q59_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q59_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q59_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q59_17 hv1 hv2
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

def w18delta_A1_7_13_17_q59 : ℚ := (183/7735 : ℚ)
theorem w18LBgt_A1_7_13_17_q59_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q59 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q59]

theorem w18LBgt_A1_7_13_17_q59_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q59 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q59_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q59 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q59_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q59 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q59_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q59 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q59]

theorem w18LBle_A1_7_13_17_q59_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q59 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q59_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q59 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q59_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q59 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q59_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (7088/626535 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q59_3 hv1 hv2) hv
  have hγ : (7088/626535 : ℚ) = w18delta_A1_7_13_17_q59 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q59_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (176/54145 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q59_7 hv1 hv2) hv
  have hγ : (176/54145 : ℚ) = w18delta_A1_7_13_17_q59 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q59_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (1784/100555 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q59_13 hv1 hv2) hv
  have hγ : (1784/100555 : ℚ) = w18delta_A1_7_13_17_q59 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q59_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (2656/131495 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q59) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q59_17 hv1 hv2) hv
  have hγ : (2656/131495 : ℚ) = w18delta_A1_7_13_17_q59 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q59]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q59_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (512/268515 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q59) (γnew := (512/268515 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 4 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (176/54145 : ℚ) else (7088/626535 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (176/54145 : ℚ); norm_num
    · show (0 : ℚ) < (7088/626535 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (176/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q59_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (7088/626535 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (512/268515 : ℚ) ≤ (176/54145 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((176/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (512/268515 : ℚ) ≤ (7088/626535 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((7088/626535 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (14848/2714985 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q59) (γnew := (14848/2714985 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1784/100555 : ℚ) else (7088/626535 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1784/100555 : ℚ); norm_num
    · show (0 : ℚ) < (7088/626535 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (1784/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q59_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (7088/626535 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (14848/2714985 : ℚ) ≤ (1784/100555 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((1784/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (14848/2714985 : ℚ) ≤ (7088/626535 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((7088/626535 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h3v,h13v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (9344/1183455 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q59) (γnew := (9344/1183455 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2656/131495 : ℚ) else (7088/626535 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2656/131495 : ℚ); norm_num
    · show (0 : ℚ) < (7088/626535 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (2656/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q59_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (7088/626535 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q59_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (9344/1183455 : ℚ) ≤ (2656/131495 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((2656/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (9344/1183455 : ℚ) ≤ (7088/626535 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((7088/626535 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q59_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (25664/9150505 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q59) (γnew := (25664/9150505 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1784/100555 : ℚ) else (176/54145 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1784/100555 : ℚ); norm_num
    · show (0 : ℚ) < (176/54145 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (1784/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q59_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (176/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (25664/9150505 : ℚ) ≤ (1784/100555 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1784/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (25664/9150505 : ℚ) ≤ (176/54145 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((176/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (47744/15647905 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q59) (γnew := (47744/15647905 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2656/131495 : ℚ) else (176/54145 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2656/131495 : ℚ); norm_num
    · show (0 : ℚ) < (176/54145 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (2656/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q59_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (176/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q59_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (47744/15647905 : ℚ) ≤ (2656/131495 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2656/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (47744/15647905 : ℚ) ≤ (176/54145 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((176/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (24448/1709435 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q59) (γnew := (24448/1709435 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (2656/131495 : ℚ) else (1784/100555 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2656/131495 : ℚ); norm_num
    · show (0 : ℚ) < (1784/100555 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (2656/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q59_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (1784/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q59_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (24448/1709435 : ℚ) ≤ (2656/131495 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2656/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (24448/1709435 : ℚ) ≤ (1784/100555 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1784/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q59_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (3968/2714985 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q59) (γnew := (3968/2714985 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (25664/9150505 : ℚ) else if p = 7 then (14848/2714985 : ℚ) else (512/268515 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (25664/9150505 : ℚ); norm_num
    · show (0 : ℚ) < (14848/2714985 : ℚ); norm_num
    · show (0 : ℚ) < (512/268515 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (25664/9150505 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q59_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (14848/2714985 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q59_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (512/268515 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q59_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3968/2714985 : ℚ) ≤ (25664/9150505 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((25664/9150505 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (3968/2714985 : ℚ) ≤ (14848/2714985 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((14848/2714985 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (3968/2714985 : ℚ) ≤ (512/268515 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((512/268515 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (927616/543205845 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q59) (γnew := (927616/543205845 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 4 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (47744/15647905 : ℚ) else if p = 7 then (9344/1183455 : ℚ) else (512/268515 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (47744/15647905 : ℚ); norm_num
    · show (0 : ℚ) < (9344/1183455 : ℚ); norm_num
    · show (0 : ℚ) < (512/268515 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (47744/15647905 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q59_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (9344/1183455 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q59_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (512/268515 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q59_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (927616/543205845 : ℚ) ≤ (47744/15647905 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((47744/15647905 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (927616/543205845 : ℚ) ≤ (9344/1183455 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((9344/1183455 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (927616/543205845 : ℚ) ≤ (512/268515 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((512/268515 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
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
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (10624/5128305 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q59) (γnew := (10624/5128305 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (24448/1709435 : ℚ) else if p = 13 then (9344/1183455 : ℚ) else (14848/2714985 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (24448/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (9344/1183455 : ℚ); norm_num
    · show (0 : ℚ) < (14848/2714985 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (24448/1709435 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q59_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (9344/1183455 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q59_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (14848/2714985 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q59_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10624/5128305 : ℚ) ≤ (24448/1709435 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((24448/1709435 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (10624/5128305 : ℚ) ≤ (9344/1183455 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((9344/1183455 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (10624/5128305 : ℚ) ≤ (14848/2714985 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((14848/2714985 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18gap_A1_7_13_17_q59_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (6889856/2644495945 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q59) (γnew := (6889856/2644495945 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (24448/1709435 : ℚ) else if p = 13 then (47744/15647905 : ℚ) else (25664/9150505 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (24448/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (47744/15647905 : ℚ); norm_num
    · show (0 : ℚ) < (25664/9150505 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (24448/1709435 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q59_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (47744/15647905 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q59_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (25664/9150505 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q59_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q59_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q59_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6889856/2644495945 : ℚ) ≤ (24448/1709435 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((24448/1709435 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (6889856/2644495945 : ℚ) ≤ (47744/15647905 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((47744/15647905 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
    · show (6889856/2644495945 : ℚ) ≤ (25664/9150505 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((25664/9150505 : ℚ) + (1 - w18delta_A1_7_13_17_q59)); norm_num [w18delta_A1_7_13_17_q59]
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
    rw [h7v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q59]
  · exact he

theorem w18capgap_A1_7_13_17_q59_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (6889856/2644495945 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q59_7_13_17 he

theorem w18capgap_A1_7_13_17_q59_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (10624/5128305 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q59_3_13_17 he

theorem w18capgap_A1_7_13_17_q59_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (927616/543205845 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q59_3_7_17 he

theorem w18capgap_A1_7_13_17_q59_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q59 ∨ 1 - w18delta_A1_7_13_17_q59 + (3968/2714985 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q59_3_7_13 he

theorem w18win_A1_7_13_17_q59 {M' : ℕ} (hq : Nat.Prime 59) (hqM' : ¬59 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((59 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (59 : ℚ) * (M' : ℚ))
    (hE52 : ((59 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (59 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 59 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q59) (γf := (fun p => if p = 3 then (6889856/2644495945 : ℚ) else if p = 7 then (10624/5128305 : ℚ) else if p = 13 then (927616/543205845 : ℚ) else (3968/2714985 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q59]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (6889856/2644495945 : ℚ); norm_num
    · show (0 : ℚ) < (10624/5128305 : ℚ); norm_num
    · show (0 : ℚ) < (927616/543205845 : ℚ); norm_num
    · show (0 : ℚ) < (3968/2714985 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q59_3 he
    · exact w18capgap_A1_7_13_17_q59_7 he
    · exact w18capgap_A1_7_13_17_q59_13 he
    · exact w18capgap_A1_7_13_17_q59_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q59_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q59_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q59_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q59_17 hv1 hv2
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

def w18delta_A1_7_11_13_q61 : ℚ := (1751/31031 : ℚ)
theorem w18LBgt_A1_7_11_13_q61_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q61 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q61]

theorem w18LBgt_A1_7_11_13_q61_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q61 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q61_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q61 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q61_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q61 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q61_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q61 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q61]

theorem w18LBle_A1_7_11_13_q61_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q61 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q61_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q61 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q61_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q61 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q61_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16246/837837 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_13_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q61_3 hv1 hv2) hv
  have hγ : (16246/837837 : ℚ) = w18delta_A1_7_11_13_q61 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_13_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q61_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (7824/217217 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q61_7 hv1 hv2) hv
  have hγ : (7824/217217 : ℚ) = w18delta_A1_7_11_13_q61 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q61_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16440/341341 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q61_11 hv1 hv2) hv
  have hγ : (16440/341341 : ℚ) = w18delta_A1_7_11_13_q61 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q61_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (20376/403403 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q61_13 hv1 hv2) hv
  have hγ : (20376/403403 : ℚ) = w18delta_A1_7_11_13_q61 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q61_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (75644/4561557 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_13_q61) (γnew := (75644/4561557 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (7824/217217 : ℚ) else (16246/837837 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7824/217217 : ℚ); norm_num
    · show (0 : ℚ) < (16246/837837 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (7824/217217 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q61_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16246/837837 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (75644/4561557 : ℚ) ≤ (7824/217217 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((7824/217217 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (75644/4561557 : ℚ) ≤ (16246/837837 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((16246/837837 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_13_q61]
  · exact he

theorem w18gap_A1_7_11_13_q61_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (35120/3072069 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_13_q61) (γnew := (35120/3072069 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (16440/341341 : ℚ) else (16246/837837 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16440/341341 : ℚ); norm_num
    · show (0 : ℚ) < (16246/837837 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16440/341341 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q61_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16246/837837 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (35120/3072069 : ℚ) ≤ (16440/341341 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((16440/341341 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (35120/3072069 : ℚ) ≤ (16246/837837 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((16246/837837 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (3824/279279 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_11_13_q61) (γnew := (3824/279279 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (20376/403403 : ℚ) else (16246/837837 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (20376/403403 : ℚ); norm_num
    · show (0 : ℚ) < (16246/837837 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (20376/403403 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q61_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16246/837837 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_13_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3824/279279 : ℚ) ≤ (20376/403403 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((20376/403403 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (3824/279279 : ℚ) ≤ (16246/837837 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((16246/837837 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (66720/2389387 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q61) (γnew := (66720/2389387 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (16440/341341 : ℚ) else (7824/217217 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16440/341341 : ℚ); norm_num
    · show (0 : ℚ) < (7824/217217 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16440/341341 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q61_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (7824/217217 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (66720/2389387 : ℚ) ≤ (16440/341341 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((16440/341341 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (66720/2389387 : ℚ) ≤ (7824/217217 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((7824/217217 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (12192/403403 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q61) (γnew := (12192/403403 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (20376/403403 : ℚ) else (7824/217217 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (20376/403403 : ℚ); norm_num
    · show (0 : ℚ) < (7824/217217 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (20376/403403 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q61_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (7824/217217 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (12192/403403 : ℚ) ≤ (20376/403403 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((20376/403403 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (12192/403403 : ℚ) ≤ (7824/217217 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((7824/217217 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (187680/4437433 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q61) (γnew := (187680/4437433 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (20376/403403 : ℚ) else (16440/341341 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (20376/403403 : ℚ); norm_num
    · show (0 : ℚ) < (16440/341341 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (20376/403403 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q61_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (16440/341341 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q61_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (187680/4437433 : ℚ) ≤ (20376/403403 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((20376/403403 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (187680/4437433 : ℚ) ≤ (16440/341341 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((16440/341341 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (144640/16725709 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_13_q61) (γnew := (144640/16725709 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (66720/2389387 : ℚ) else if p = 7 then (35120/3072069 : ℚ) else (75644/4561557 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (66720/2389387 : ℚ); norm_num
    · show (0 : ℚ) < (35120/3072069 : ℚ); norm_num
    · show (0 : ℚ) < (75644/4561557 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (66720/2389387 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q61_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (35120/3072069 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q61_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (75644/4561557 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q61_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (144640/16725709 : ℚ) ≤ (66720/2389387 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((66720/2389387 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (144640/16725709 : ℚ) ≤ (35120/3072069 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((35120/3072069 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (144640/16725709 : ℚ) ≤ (75644/4561557 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((75644/4561557 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (2368/217217 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_11_13_q61) (γnew := (2368/217217 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (12192/403403 : ℚ) else if p = 7 then (3824/279279 : ℚ) else (75644/4561557 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (12192/403403 : ℚ); norm_num
    · show (0 : ℚ) < (3824/279279 : ℚ); norm_num
    · show (0 : ℚ) < (75644/4561557 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (12192/403403 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q61_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (3824/279279 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q61_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (75644/4561557 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_13_q61_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2368/217217 : ℚ) ≤ (12192/403403 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((12192/403403 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (2368/217217 : ℚ) ≤ (3824/279279 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((3824/279279 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (2368/217217 : ℚ) ≤ (75644/4561557 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((75644/4561557 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_3_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (5920/1024023 : ℚ) ≤ w15Pi {3,11,13} e := by
  apply w15_gap_step (S := {3,11,13}) (δ := w18delta_A1_7_11_13_q61) (γnew := (5920/1024023 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (187680/4437433 : ℚ) else if p = 11 then (3824/279279 : ℚ) else (35120/3072069 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (187680/4437433 : ℚ); norm_num
    · show (0 : ℚ) < (3824/279279 : ℚ); norm_num
    · show (0 : ℚ) < (35120/3072069 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (187680/4437433 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q61_11_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 11 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (3824/279279 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_11_13_q61_3_13 he'
    · have hS : ({3,11,13} : Finset ℕ).erase 13 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (35120/3072069 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_13_q61_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (5920/1024023 : ℚ) ≤ (187680/4437433 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((187680/4437433 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (5920/1024023 : ℚ) ≤ (3824/279279 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((3824/279279 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (5920/1024023 : ℚ) ≤ (35120/3072069 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((35120/3072069 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q61_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (98400/4437433 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q61) (γnew := (98400/4437433 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (187680/4437433 : ℚ) else if p = 11 then (12192/403403 : ℚ) else (66720/2389387 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (187680/4437433 : ℚ); norm_num
    · show (0 : ℚ) < (12192/403403 : ℚ); norm_num
    · show (0 : ℚ) < (66720/2389387 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (187680/4437433 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q61_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (12192/403403 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q61_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (66720/2389387 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q61_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (98400/4437433 : ℚ) ≤ (187680/4437433 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((187680/4437433 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (98400/4437433 : ℚ) ≤ (12192/403403 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((12192/403403 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
    · show (98400/4437433 : ℚ) ≤ (66720/2389387 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((66720/2389387 : ℚ) + (1 - w18delta_A1_7_11_13_q61)); norm_num [w18delta_A1_7_11_13_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q61_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (98400/4437433 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q61_7_11_13 he

theorem w18capgap_A1_7_11_13_q61_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (5920/1024023 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 7 = {3,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q61_3_11_13 he

theorem w18capgap_A1_7_11_13_q61_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (2368/217217 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 11 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q61_3_7_13 he

theorem w18capgap_A1_7_11_13_q61_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_11_13_q61 ∨ 1 - w18delta_A1_7_11_13_q61 + (144640/16725709 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 13 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q61_3_7_11 he

theorem w18win_A1_7_11_13_q61 {M' : ℕ} (hq : Nat.Prime 61) (hqM' : ¬61 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((61 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (61 : ℚ) * (M' : ℚ))
    (hE52 : ((61 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (61 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 61 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,13}) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q61) (γf := (fun p => if p = 3 then (98400/4437433 : ℚ) else if p = 7 then (5920/1024023 : ℚ) else if p = 11 then (2368/217217 : ℚ) else (144640/16725709 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 0 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,13}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,13}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (98400/4437433 : ℚ); norm_num
    · show (0 : ℚ) < (5920/1024023 : ℚ); norm_num
    · show (0 : ℚ) < (2368/217217 : ℚ); norm_num
    · show (0 : ℚ) < (144640/16725709 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_13_q61_3 he
    · exact w18capgap_A1_7_11_13_q61_7 he
    · exact w18capgap_A1_7_11_13_q61_11 he
    · exact w18capgap_A1_7_11_13_q61_13 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_13_q61_3 hv1 hv2
    · exact w18LBle_A1_7_11_13_q61_7 hv1 hv2
    · exact w18LBle_A1_7_11_13_q61_11 hv1 hv2
    · exact w18LBle_A1_7_11_13_q61_13 hv1 hv2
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

def w18delta_A1_7_11_17_q61 : ℚ := (1539/40579 : ℚ)
theorem w18LBgt_A1_7_11_17_q61_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q61 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q61]

theorem w18LBgt_A1_7_11_17_q61_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q61 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q61_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q61 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q61_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q61 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q61_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q61 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q61]

theorem w18LBle_A1_7_11_17_q61_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q61 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q61_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q61 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q61_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q61 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q61_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (974/1095633 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q61_3 hv1 hv2) hv
  have hγ : (974/1095633 : ℚ) = w18delta_A1_7_11_17_q61 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q61_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (4976/284053 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q61_7 hv1 hv2) hv
  have hγ : (4976/284053 : ℚ) = w18delta_A1_7_11_17_q61 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q61_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (13240/446369 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q61_11 hv1 hv2) hv
  have hγ : (13240/446369 : ℚ) = w18delta_A1_7_11_17_q61 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q61_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (23776/689843 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q61_17 hv1 hv2) hv
  have hγ : (23776/689843 : ℚ) = w18delta_A1_7_11_17_q61 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q61_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (61120/125267373 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q61) (γnew := (61120/125267373 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4976/284053 : ℚ) else (974/1095633 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4976/284053 : ℚ); norm_num
    · show (0 : ℚ) < (974/1095633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (4976/284053 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q61_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (974/1095633 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (61120/125267373 : ℚ) ≤ (4976/284053 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((4976/284053 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (61120/125267373 : ℚ) ≤ (974/1095633 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((974/1095633 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q61]
  · exact he

theorem w18gap_A1_7_11_17_q61_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (21940/132571593 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q61) (γnew := (21940/132571593 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (13240/446369 : ℚ) else (974/1095633 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13240/446369 : ℚ); norm_num
    · show (0 : ℚ) < (974/1095633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (13240/446369 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q61_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (974/1095633 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (21940/132571593 : ℚ) ≤ (13240/446369 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((13240/446369 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (21940/132571593 : ℚ) ≤ (974/1095633 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((974/1095633 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc11 with h11v|h11v <;> rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_17_q61]
  · exact he

theorem w18gap_A1_7_11_17_q61_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (219424/316637937 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q61) (γnew := (219424/316637937 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (23776/689843 : ℚ) else (974/1095633 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23776/689843 : ℚ); norm_num
    · show (0 : ℚ) < (974/1095633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (23776/689843 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q61_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (974/1095633 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (219424/316637937 : ℚ) ≤ (23776/689843 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((23776/689843 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (219424/316637937 : ℚ) ≤ (974/1095633 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((974/1095633 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h17v] <;> norm_num [w18delta_A1_7_11_17_q61]
  · exact he

theorem w18gap_A1_7_11_17_q61_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (29440/3124583 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q61) (γnew := (29440/3124583 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (13240/446369 : ℚ) else (4976/284053 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13240/446369 : ℚ); norm_num
    · show (0 : ℚ) < (4976/284053 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (13240/446369 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q61_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (4976/284053 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (29440/3124583 : ℚ) ≤ (13240/446369 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((13240/446369 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (29440/3124583 : ℚ) ≤ (4976/284053 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4976/284053 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q61_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (68224/4828901 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q61) (γnew := (68224/4828901 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (23776/689843 : ℚ) else (4976/284053 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23776/689843 : ℚ); norm_num
    · show (0 : ℚ) < (4976/284053 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (23776/689843 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q61_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (4976/284053 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (68224/4828901 : ℚ) ≤ (23776/689843 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((23776/689843 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (68224/4828901 : ℚ) ≤ (4976/284053 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4976/284053 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q61_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (199040/7588273 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q61) (γnew := (199040/7588273 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (23776/689843 : ℚ) else (13240/446369 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23776/689843 : ℚ); norm_num
    · show (0 : ℚ) < (13240/446369 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (23776/689843 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q61_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (13240/446369 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q61_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (199040/7588273 : ℚ) ≤ (23776/689843 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((23776/689843 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (199040/7588273 : ℚ) ≤ (13240/446369 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((13240/446369 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q61_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (1640680/15157352133 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q61) (γnew := (1640680/15157352133 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 3 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (29440/3124583 : ℚ) else if p = 7 then (21940/132571593 : ℚ) else (61120/125267373 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (29440/3124583 : ℚ); norm_num
    · show (0 : ℚ) < (21940/132571593 : ℚ); norm_num
    · show (0 : ℚ) < (61120/125267373 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (29440/3124583 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q61_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (21940/132571593 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q61_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (61120/125267373 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q61_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1640680/15157352133 : ℚ) ≤ (29440/3124583 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((29440/3124583 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (1640680/15157352133 : ℚ) ≤ (21940/132571593 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((21940/132571593 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (1640680/15157352133 : ℚ) ≤ (61120/125267373 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((61120/125267373 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 ∨ e' 7 = 3 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v|h7v <;> rcases hc11 with h11v|h11v <;> rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q61]
  · exact he

theorem w18gap_A1_7_11_17_q61_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (10570880/36202270797 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q61) (γnew := (10570880/36202270797 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (68224/4828901 : ℚ) else if p = 7 then (219424/316637937 : ℚ) else (61120/125267373 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (68224/4828901 : ℚ); norm_num
    · show (0 : ℚ) < (219424/316637937 : ℚ); norm_num
    · show (0 : ℚ) < (61120/125267373 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (68224/4828901 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q61_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (219424/316637937 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q61_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (61120/125267373 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q61_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10570880/36202270797 : ℚ) ≤ (68224/4828901 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((68224/4828901 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (10570880/36202270797 : ℚ) ≤ (219424/316637937 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((219424/316637937 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (10570880/36202270797 : ℚ) ≤ (61120/125267373 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((61120/125267373 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 ∨ e' 7 = 3 := by omega
    have h17v : e' 17 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v|h7v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q61]
  · exact he

theorem w18gap_A1_7_11_17_q61_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (11143040/72369359601 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q61) (γnew := (11143040/72369359601 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (199040/7588273 : ℚ) else if p = 11 then (219424/316637937 : ℚ) else (21940/132571593 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (199040/7588273 : ℚ); norm_num
    · show (0 : ℚ) < (219424/316637937 : ℚ); norm_num
    · show (0 : ℚ) < (21940/132571593 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (199040/7588273 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q61_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (219424/316637937 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q61_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (21940/132571593 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q61_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (11143040/72369359601 : ℚ) ≤ (199040/7588273 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((199040/7588273 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (11143040/72369359601 : ℚ) ≤ (219424/316637937 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((219424/316637937 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (11143040/72369359601 : ℚ) ≤ (21940/132571593 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((21940/132571593 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    have hc17 : e' 17 = 1 ∨ e' 17 = 2 := by omega
    rcases hc11 with h11v|h11v <;> rcases hc17 with h17v|h17v <;> rw [h3v,h11v,h17v] <;> norm_num [w18delta_A1_7_11_17_q61]
  · exact he

theorem w18gap_A1_7_11_17_q61_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (321920/53117911 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q61) (γnew := (321920/53117911 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 11 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (199040/7588273 : ℚ) else if p = 11 then (68224/4828901 : ℚ) else (29440/3124583 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (199040/7588273 : ℚ); norm_num
    · show (0 : ℚ) < (68224/4828901 : ℚ); norm_num
    · show (0 : ℚ) < (29440/3124583 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (199040/7588273 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q61_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (68224/4828901 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q61_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (29440/3124583 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q61_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (321920/53117911 : ℚ) ≤ (199040/7588273 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((199040/7588273 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (321920/53117911 : ℚ) ≤ (68224/4828901 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((68224/4828901 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
    · show (321920/53117911 : ℚ) ≤ (29440/3124583 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((29440/3124583 : ℚ) + (1 - w18delta_A1_7_11_17_q61)); norm_num [w18delta_A1_7_11_17_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q61_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (321920/53117911 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q61_7_11_17 he

theorem w18capgap_A1_7_11_17_q61_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (11143040/72369359601 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q61_3_11_17 he

theorem w18capgap_A1_7_11_17_q61_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (10570880/36202270797 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q61_3_7_17 he

theorem w18capgap_A1_7_11_17_q61_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q61 ∨ 1 - w18delta_A1_7_11_17_q61 + (1640680/15157352133 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q61_3_7_11 he

theorem w18win_A1_7_11_17_q61 {M' : ℕ} (hq : Nat.Prime 61) (hqM' : ¬61 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((61 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (61 : ℚ) * (M' : ℚ))
    (hE52 : ((61 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (61 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 61 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q61) (γf := (fun p => if p = 3 then (321920/53117911 : ℚ) else if p = 7 then (11143040/72369359601 : ℚ) else if p = 11 then (10570880/36202270797 : ℚ) else (1640680/15157352133 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 3 else if p = 11 then 2 else 2)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (321920/53117911 : ℚ); norm_num
    · show (0 : ℚ) < (11143040/72369359601 : ℚ); norm_num
    · show (0 : ℚ) < (10570880/36202270797 : ℚ); norm_num
    · show (0 : ℚ) < (1640680/15157352133 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q61_3 he
    · exact w18capgap_A1_7_11_17_q61_7 he
    · exact w18capgap_A1_7_11_17_q61_11 he
    · exact w18capgap_A1_7_11_17_q61_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q61_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q61_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q61_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q61_17 hv1 hv2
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

def w18delta_A1_7_13_17_q61 : ℚ := (1109/47957 : ℚ)
theorem w18LBgt_A1_7_13_17_q61_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q61 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q61]

theorem w18LBgt_A1_7_13_17_q61_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q61 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q61_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q61 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q61_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q61 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q61_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_13_17_q61 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_13_17_q61]

theorem w18LBle_A1_7_13_17_q61_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q61 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q61_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q61 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q61_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q61 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q61_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (41872/3884517 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_13_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q61_3 hv1 hv2) hv
  have hγ : (41872/3884517 : ℚ) = w18delta_A1_7_13_17_q61 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_13_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q61_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (912/335699 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q61_7 hv1 hv2) hv
  have hγ : (912/335699 : ℚ) = w18delta_A1_7_13_17_q61 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q61_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (10728/623441 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q61_13 hv1 hv2) hv
  have hγ : (10728/623441 : ℚ) = w18delta_A1_7_13_17_q61 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q61_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16032/815269 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q61) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q61_17 hv1 hv2) hv
  have hγ : (16032/815269 : ℚ) = w18delta_A1_7_13_17_q61 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q61]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q61_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16000/11653551 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q61) (γnew := (16000/11653551 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 4 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (912/335699 : ℚ) else (41872/3884517 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (912/335699 : ℚ); norm_num
    · show (0 : ℚ) < (41872/3884517 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (912/335699 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q61_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (41872/3884517 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (16000/11653551 : ℚ) ≤ (912/335699 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((912/335699 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (16000/11653551 : ℚ) ≤ (41872/3884517 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((41872/3884517 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have h7v : e' 7 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (83072/16832907 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q61) (γnew := (83072/16832907 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10728/623441 : ℚ) else (41872/3884517 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10728/623441 : ℚ); norm_num
    · show (0 : ℚ) < (41872/3884517 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (10728/623441 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q61_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (41872/3884517 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (83072/16832907 : ℚ) ≤ (10728/623441 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((10728/623441 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (83072/16832907 : ℚ) ≤ (41872/3884517 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((41872/3884517 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h3v,h13v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (54016/7337421 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q61) (γnew := (54016/7337421 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 3 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (16032/815269 : ℚ) else (41872/3884517 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16032/815269 : ℚ); norm_num
    · show (0 : ℚ) < (41872/3884517 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16032/815269 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q61_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (41872/3884517 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q61_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (54016/7337421 : ℚ) ≤ (16032/815269 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((16032/815269 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (54016/7337421 : ℚ) ≤ (41872/3884517 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((41872/3884517 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q61_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (128832/56733131 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q61) (γnew := (128832/56733131 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (10728/623441 : ℚ) else (912/335699 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (10728/623441 : ℚ); norm_num
    · show (0 : ℚ) < (912/335699 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (10728/623441 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q61_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (912/335699 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (128832/56733131 : ℚ) ≤ (10728/623441 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((10728/623441 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (128832/56733131 : ℚ) ≤ (912/335699 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((912/335699 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rw [h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (244224/97017011 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q61) (γnew := (244224/97017011 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (16032/815269 : ℚ) else (912/335699 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16032/815269 : ℚ); norm_num
    · show (0 : ℚ) < (912/335699 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16032/815269 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q61_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (912/335699 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q61_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (244224/97017011 : ℚ) ≤ (16032/815269 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((16032/815269 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (244224/97017011 : ℚ) ≤ (912/335699 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((912/335699 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (145920/10598497 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q61) (γnew := (145920/10598497 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (16032/815269 : ℚ) else (10728/623441 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16032/815269 : ℚ); norm_num
    · show (0 : ℚ) < (10728/623441 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16032/815269 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q61_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (10728/623441 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q61_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (145920/10598497 : ℚ) ≤ (16032/815269 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((16032/815269 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (145920/10598497 : ℚ) ≤ (10728/623441 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((10728/623441 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q61_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (15616/16832907 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q61) (γnew := (15616/16832907 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 5 else if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (128832/56733131 : ℚ) else if p = 7 then (83072/16832907 : ℚ) else (16000/11653551 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (128832/56733131 : ℚ); norm_num
    · show (0 : ℚ) < (83072/16832907 : ℚ); norm_num
    · show (0 : ℚ) < (16000/11653551 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (128832/56733131 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q61_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (83072/16832907 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q61_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16000/11653551 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q61_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (15616/16832907 : ℚ) ≤ (128832/56733131 : ℚ) - (1 / (3 : ℚ) ^ (5 + 2)) * ((128832/56733131 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (15616/16832907 : ℚ) ≤ (83072/16832907 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((83072/16832907 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (15616/16832907 : ℚ) ≤ (16000/11653551 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((16000/11653551 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (5 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 ∨ e' 3 = 5 := by omega
    have hc7 : e' 7 = 1 ∨ e' 7 = 2 := by omega
    have h13v : e' 13 = 1 := by omega
    rcases hc3 with h3v|h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (3953408/3367876239 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q61) (γnew := (3953408/3367876239 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 5 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (244224/97017011 : ℚ) else if p = 7 then (54016/7337421 : ℚ) else (16000/11653551 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (244224/97017011 : ℚ); norm_num
    · show (0 : ℚ) < (54016/7337421 : ℚ); norm_num
    · show (0 : ℚ) < (16000/11653551 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (244224/97017011 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q61_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (54016/7337421 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q61_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (16000/11653551 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q61_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3953408/3367876239 : ℚ) ≤ (244224/97017011 : ℚ) - (1 / (3 : ℚ) ^ (5 + 2)) * ((244224/97017011 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (3953408/3367876239 : ℚ) ≤ (54016/7337421 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((54016/7337421 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (3953408/3367876239 : ℚ) ≤ (16000/11653551 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((16000/11653551 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (5 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 ∨ e' 3 = 5 := by omega
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rcases hc3 with h3v|h3v|h3v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (48896/31795491 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q61) (γnew := (48896/31795491 : ℚ)) (LB := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (145920/10598497 : ℚ) else if p = 13 then (54016/7337421 : ℚ) else (83072/16832907 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (145920/10598497 : ℚ); norm_num
    · show (0 : ℚ) < (54016/7337421 : ℚ); norm_num
    · show (0 : ℚ) < (83072/16832907 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (145920/10598497 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q61_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (54016/7337421 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q61_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (83072/16832907 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q61_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (48896/31795491 : ℚ) ≤ (145920/10598497 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((145920/10598497 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (48896/31795491 : ℚ) ≤ (54016/7337421 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((54016/7337421 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (48896/31795491 : ℚ) ≤ (83072/16832907 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((83072/16832907 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have h13v : e' 13 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18gap_A1_7_13_17_q61_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (33964800/16395874859 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q61) (γnew := (33964800/16395874859 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (145920/10598497 : ℚ) else if p = 13 then (244224/97017011 : ℚ) else (128832/56733131 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (145920/10598497 : ℚ); norm_num
    · show (0 : ℚ) < (244224/97017011 : ℚ); norm_num
    · show (0 : ℚ) < (128832/56733131 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (145920/10598497 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q61_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (244224/97017011 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q61_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (128832/56733131 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q61_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q61_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q61_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (33964800/16395874859 : ℚ) ≤ (145920/10598497 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((145920/10598497 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (33964800/16395874859 : ℚ) ≤ (244224/97017011 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((244224/97017011 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
    · show (33964800/16395874859 : ℚ) ≤ (128832/56733131 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((128832/56733131 : ℚ) + (1 - w18delta_A1_7_13_17_q61)); norm_num [w18delta_A1_7_13_17_q61]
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
    rw [h7v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q61]
  · exact he

theorem w18capgap_A1_7_13_17_q61_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (33964800/16395874859 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q61_7_13_17 he

theorem w18capgap_A1_7_13_17_q61_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (48896/31795491 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q61_3_13_17 he

theorem w18capgap_A1_7_13_17_q61_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (3953408/3367876239 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q61_3_7_17 he

theorem w18capgap_A1_7_13_17_q61_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q61 ∨ 1 - w18delta_A1_7_13_17_q61 + (15616/16832907 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q61_3_7_13 he

theorem w18win_A1_7_13_17_q61 {M' : ℕ} (hq : Nat.Prime 61) (hqM' : ¬61 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((61 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (61 : ℚ) * (M' : ℚ))
    (hE52 : ((61 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (61 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 61 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q61) (γf := (fun p => if p = 3 then (33964800/16395874859 : ℚ) else if p = 7 then (48896/31795491 : ℚ) else if p = 13 then (3953408/3367876239 : ℚ) else (15616/16832907 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q61]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (33964800/16395874859 : ℚ); norm_num
    · show (0 : ℚ) < (48896/31795491 : ℚ); norm_num
    · show (0 : ℚ) < (3953408/3367876239 : ℚ); norm_num
    · show (0 : ℚ) < (15616/16832907 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q61_3 he
    · exact w18capgap_A1_7_13_17_q61_7 he
    · exact w18capgap_A1_7_13_17_q61_13 he
    · exact w18capgap_A1_7_13_17_q61_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q61_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q61_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q61_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q61_17 hv1 hv2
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
theorem w18_windowQ_betaA_q53_61 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) → (77 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    q ∈ ([53,59,61] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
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
  rcases hqmem with rfl|rfl|rfl
  · -- q = 53
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (53 : ℚ) / ((53 : ℚ) + 1)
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
        exact hgr M 53 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q53 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q53 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q53 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
  · -- q = 59
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (59 : ℚ) / ((59 : ℚ) + 1)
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
        exact hgr M 59 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q59 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q59 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q59 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
  · -- q = 61
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (61 : ℚ) / ((61 : ℚ) + 1)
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
        exact hgr M 61 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q61 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q61 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q61 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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