import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaA_q19_23)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualA_f2` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualA_f2 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) →
      (77 : ℤ) ≤ slack (M * q) D


def w18delta_A1_7_11_q19 : ℚ := (1/77 : ℚ)
theorem w18LBgt_A1_7_11_q19_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_11_q19 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_11_q19]

theorem w18LBgt_A1_7_11_q19_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_q19 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_q19]

theorem w18LBgt_A1_7_11_q19_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_q19 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_q19_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_7_11_q19 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_11_q19]

theorem w18LBle_A1_7_11_q19_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_q19 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_q19]

theorem w18LBle_A1_7_11_q19_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_q19 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_q19_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (4/6237 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_7_11_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_q19_3 hv1 hv2) hv
  have hγ : (4/6237 : ℚ) = w18delta_A1_7_11_q19 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_7_11_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_q19_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (38/3773 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_q19_7 hv1 hv2) hv
  have hγ : (38/3773 : ℚ) = w18delta_A1_7_11_q19 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_q19_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (4/847 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_q19_11 hv1 hv2) hv
  have hγ : (4/847 : ℚ) = w18delta_A1_7_11_q19 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_q19_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (164/713097 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_q19) (γnew := (164/713097 : ℚ)) (LB := (fun p => if p = 3 then 3 else 2)) (B := (fun p => if p = 3 then 3 else 3)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (38/3773 : ℚ) else (4/6237 : ℚ)))
  · norm_num [w18delta_A1_7_11_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (38/3773 : ℚ); norm_num
    · show (0 : ℚ) < (4/6237 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (38/3773 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_q19_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (4/6237 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_q19_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_11_q19_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (164/713097 : ℚ) ≤ (38/3773 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((38/3773 : ℚ) + (1 - w18delta_A1_7_11_q19)); norm_num [w18delta_A1_7_11_q19]
    · show (164/713097 : ℚ) ≤ (4/6237 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((4/6237 : ℚ) + (1 - w18delta_A1_7_11_q19)); norm_num [w18delta_A1_7_11_q19]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 3 := by omega
    have hc7 : e' 7 = 2 ∨ e' 7 = 3 := by omega
    rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_q19]
  · exact he

theorem w18gap_A1_7_11_q19_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (1588/2767149 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_q19) (γnew := (1588/2767149 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 4 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4/847 : ℚ) else (4/6237 : ℚ)))
  · norm_num [w18delta_A1_7_11_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4/847 : ℚ); norm_num
    · show (0 : ℚ) < (4/6237 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (4/847 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_q19_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (4/6237 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_q19_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_11_q19_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1588/2767149 : ℚ) ≤ (4/847 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((4/847 : ℚ) + (1 - w18delta_A1_7_11_q19)); norm_num [w18delta_A1_7_11_q19]
    · show (1588/2767149 : ℚ) ≤ (4/6237 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((4/6237 : ℚ) + (1 - w18delta_A1_7_11_q19)); norm_num [w18delta_A1_7_11_q19]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 3 ∨ e' 3 = 4 := by omega
    have hc11 : e' 11 = 1 ∨ e' 11 = 2 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc11 with h11v|h11v <;> rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_q19]
  · exact he

theorem w18gap_A1_7_11_q19_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (76/41503 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_q19) (γnew := (76/41503 : ℚ)) (LB := (fun p => if p = 7 then 2 else 1)) (B := (fun p => if p = 7 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (4/847 : ℚ) else (38/3773 : ℚ)))
  · norm_num [w18delta_A1_7_11_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4/847 : ℚ); norm_num
    · show (0 : ℚ) < (38/3773 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (4/847 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_q19_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (38/3773 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_q19_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (76/41503 : ℚ) ≤ (4/847 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((4/847 : ℚ) + (1 - w18delta_A1_7_11_q19)); norm_num [w18delta_A1_7_11_q19]
    · show (76/41503 : ℚ) ≤ (38/3773 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((38/3773 : ℚ) + (1 - w18delta_A1_7_11_q19)); norm_num [w18delta_A1_7_11_q19]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h7v,h11v] <;> norm_num [w18delta_A1_7_11_q19]
  · exact he

theorem w18capgap_A1_7_11_q19_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (76/41503 : ℚ) ≤ w15Pi (({3,7,11} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_q19_7_11 he

theorem w18capgap_A1_7_11_q19_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (1588/2767149 : ℚ) ≤ w15Pi (({3,7,11} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_q19_3_11 he

theorem w18capgap_A1_7_11_q19_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_q19 ∨ 1 - w18delta_A1_7_11_q19 + (164/713097 : ℚ) ≤ w15Pi (({3,7,11} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_q19_3_7 he

theorem w18win_A1_7_11_q19 {M' : ℕ} (hq : Nat.Prime 19) (hqM' : ¬19 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11} : Finset ℕ))
    (hE0 : 0 ≤ ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ))
    (hE52 : ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 19 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11}) (Iinf := ∏ p ∈ ({3,7,11} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_q19) (γf := (fun p => if p = 3 then (76/41503 : ℚ) else if p = 7 then (1588/2767149 : ℚ) else (164/713097 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 7 then 2 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else 2)) (MOf := fun e => ∏ p ∈ {3,7,11}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (76/41503 : ℚ); norm_num
    · show (0 : ℚ) < (1588/2767149 : ℚ); norm_num
    · show (0 : ℚ) < (164/713097 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18capgap_A1_7_11_q19_3 he
    · exact w18capgap_A1_7_11_q19_7 he
    · exact w18capgap_A1_7_11_q19_11 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBle_A1_7_11_q19_3 hv1 hv2
    · exact w18LBle_A1_7_11_q19_7 hv1 hv2
    · exact w18LBle_A1_7_11_q19_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,11}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,11}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (3 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_11_13_q19 : ℚ := (89/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q19_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q19 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q19_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q19 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q19_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q19 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q19_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q19 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q19]

theorem w18gap_A1_7_11_13_q19_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (480/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q19_7 hv1 hv2) hv
  have hγ : (480/7007 : ℚ) = w18delta_A1_7_11_13_q19 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q19_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (888/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q19_11 hv1 hv2) hv
  have hγ : (888/11011 : ℚ) = w18delta_A1_7_11_13_q19 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q19_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (1080/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q19_13 hv1 hv2) hv
  have hγ : (1080/13013 : ℚ) = w18delta_A1_7_11_13_q19 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q19_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (4656/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q19) (γnew := (4656/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (888/11011 : ℚ) else (480/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (888/11011 : ℚ); norm_num
    · show (0 : ℚ) < (480/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (888/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q19_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (480/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q19_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4656/77077 : ℚ) ≤ (888/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((888/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
    · show (4656/77077 : ℚ) ≤ (480/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((480/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q19_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (816/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q19) (γnew := (816/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1080/13013 : ℚ) else (480/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1080/13013 : ℚ); norm_num
    · show (0 : ℚ) < (480/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (1080/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q19_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (480/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (816/13013 : ℚ) ≤ (1080/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((1080/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
    · show (816/13013 : ℚ) ≤ (480/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((480/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q19_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (10704/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q19) (γnew := (10704/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (1080/13013 : ℚ) else (888/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1080/13013 : ℚ); norm_num
    · show (0 : ℚ) < (888/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (1080/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q19_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (888/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q19_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q19_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10704/143143 : ℚ) ≤ (1080/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1080/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
    · show (10704/143143 : ℚ) ≤ (888/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((888/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q19_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (7824/143143 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q19) (γnew := (7824/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (10704/143143 : ℚ) else if p = 11 then (816/13013 : ℚ) else (4656/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (10704/143143 : ℚ); norm_num
    · show (0 : ℚ) < (816/13013 : ℚ); norm_num
    · show (0 : ℚ) < (4656/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (10704/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q19_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (816/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q19_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (4656/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q19_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q19_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (7824/143143 : ℚ) ≤ (10704/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((10704/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
    · show (7824/143143 : ℚ) ≤ (816/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((816/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
    · show (7824/143143 : ℚ) ≤ (4656/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4656/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q19)); norm_num [w18delta_A1_7_11_13_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q19_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q19 ∨ 1 - w18delta_A1_7_11_13_q19 + (7824/143143 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q19_7_11_13 he

theorem w18win_A1_7_11_13_q19 {M' : ℕ} (hq : Nat.Prime 19) (hqM' : ¬19 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ))
    (hE52 : ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,13}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q19) (γ := (7824/143143 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q19]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_13_q19_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_13_q19_3 hv1 hv2
  · have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_11_17_q19 : ℚ := (93/1309 : ℚ)
theorem w18LBgt_A1_7_11_17_q19_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q19 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q19_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q19 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q19_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q19 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q19_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q19 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q19]

theorem w18gap_A1_7_11_17_q19_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (464/9163 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q19_7 hv1 hv2) hv
  have hγ : (464/9163 : ℚ) = w18delta_A1_7_11_17_q19 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q19_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (904/14399 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q19_11 hv1 hv2) hv
  have hγ : (904/14399 : ℚ) = w18delta_A1_7_11_17_q19 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q19_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (1504/22253 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q19_17 hv1 hv2) hv
  have hγ : (1504/22253 : ℚ) = w18delta_A1_7_11_17_q19 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q19_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (4288/100793 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q19) (γnew := (4288/100793 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (904/14399 : ℚ) else (464/9163 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (904/14399 : ℚ); norm_num
    · show (0 : ℚ) < (464/9163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (904/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q19_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (464/9163 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q19_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4288/100793 : ℚ) ≤ (904/14399 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((904/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
    · show (4288/100793 : ℚ) ≤ (464/9163 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((464/9163 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q19_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (7360/155771 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q19) (γnew := (7360/155771 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1504/22253 : ℚ) else (464/9163 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1504/22253 : ℚ); norm_num
    · show (0 : ℚ) < (464/9163 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (1504/22253 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q19_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (464/9163 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (7360/155771 : ℚ) ≤ (1504/22253 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((1504/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
    · show (7360/155771 : ℚ) ≤ (464/9163 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((464/9163 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q19_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (14528/244783 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q19) (γnew := (14528/244783 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (1504/22253 : ℚ) else (904/14399 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1504/22253 : ℚ); norm_num
    · show (0 : ℚ) < (904/14399 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (1504/22253 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q19_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (904/14399 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q19_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q19_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (14528/244783 : ℚ) ≤ (1504/22253 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1504/22253 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
    · show (14528/244783 : ℚ) ≤ (904/14399 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((904/14399 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q19_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (67136/1713481 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q19) (γnew := (67136/1713481 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (14528/244783 : ℚ) else if p = 11 then (7360/155771 : ℚ) else (4288/100793 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (14528/244783 : ℚ); norm_num
    · show (0 : ℚ) < (7360/155771 : ℚ); norm_num
    · show (0 : ℚ) < (4288/100793 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (14528/244783 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q19_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (7360/155771 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q19_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (4288/100793 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q19_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q19_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (67136/1713481 : ℚ) ≤ (14528/244783 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((14528/244783 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
    · show (67136/1713481 : ℚ) ≤ (7360/155771 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((7360/155771 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
    · show (67136/1713481 : ℚ) ≤ (4288/100793 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4288/100793 : ℚ) + (1 - w18delta_A1_7_11_17_q19)); norm_num [w18delta_A1_7_11_17_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q19_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q19 ∨ 1 - w18delta_A1_7_11_17_q19 + (67136/1713481 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q19_7_11_17 he

theorem w18win_A1_7_11_17_q19 {M' : ℕ} (hq : Nat.Prime 19) (hqM' : ¬19 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ))
    (hE52 : ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,17}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q19) (γ := (67136/1713481 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q19]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_17_q19_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_17_q19_3 hv1 hv2
  · have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_13_17_q19 : ℚ := (439/7735 : ℚ)
theorem w18LBgt_A1_7_13_17_q19_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q19 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q19]

theorem w18LBgt_A1_7_13_17_q19_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q19 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q19_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q19 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q19_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q19 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q19_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q19 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q19]

theorem w18LBle_A1_7_13_17_q19_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q19 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q19_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q19 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q19_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q19 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q19_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (4118/208845 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_13_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q19_3 hv1 hv2) hv
  have hγ : (4118/208845 : ℚ) = w18delta_A1_7_13_17_q19 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_13_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q19_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (1968/54145 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q19_7 hv1 hv2) hv
  have hγ : (1968/54145 : ℚ) = w18delta_A1_7_13_17_q19 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q19_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (5112/100555 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q19_13 hv1 hv2) hv
  have hγ : (5112/100555 : ℚ) = w18delta_A1_7_13_17_q19 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q19_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (7008/131495 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q19) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q19_17 hv1 hv2) hv
  have hγ : (7008/131495 : ℚ) = w18delta_A1_7_13_17_q19 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q19]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q19_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (32/487305 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q19) (γnew := (32/487305 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1968/54145 : ℚ) else (4118/208845 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1968/54145 : ℚ); norm_num
    · show (0 : ℚ) < (4118/208845 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (1968/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q19_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (4118/208845 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q19_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (32/487305 : ℚ) ≤ (1968/54145 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1968/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (32/487305 : ℚ) ≤ (4118/208845 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((4118/208845 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q19]
  · exact he

theorem w18gap_A1_7_13_17_q19_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (976/69615 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q19) (γnew := (976/69615 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (5112/100555 : ℚ) else (4118/208845 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5112/100555 : ℚ); norm_num
    · show (0 : ℚ) < (4118/208845 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (5112/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q19_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (4118/208845 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q19_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (976/69615 : ℚ) ≤ (5112/100555 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((5112/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (976/69615 : ℚ) ≤ (4118/208845 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4118/208845 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q19_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (6464/394485 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q19) (γnew := (6464/394485 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (7008/131495 : ℚ) else (4118/208845 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7008/131495 : ℚ); norm_num
    · show (0 : ℚ) < (4118/208845 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (7008/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q19_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (4118/208845 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q19_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (6464/394485 : ℚ) ≤ (7008/131495 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((7008/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (6464/394485 : ℚ) ≤ (4118/208845 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4118/208845 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q19_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (3072/100555 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q19) (γnew := (3072/100555 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (5112/100555 : ℚ) else (1968/54145 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5112/100555 : ℚ); norm_num
    · show (0 : ℚ) < (1968/54145 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (5112/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q19_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (1968/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3072/100555 : ℚ) ≤ (5112/100555 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((5112/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (3072/100555 : ℚ) ≤ (1968/54145 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1968/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q19_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (30336/920465 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q19) (γnew := (30336/920465 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (7008/131495 : ℚ) else (1968/54145 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7008/131495 : ℚ); norm_num
    · show (0 : ℚ) < (1968/54145 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (7008/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q19_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (1968/54145 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q19_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (30336/920465 : ℚ) ≤ (7008/131495 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((7008/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (30336/920465 : ℚ) ≤ (1968/54145 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1968/54145 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q19_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (81024/1709435 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q19) (γnew := (81024/1709435 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (7008/131495 : ℚ) else (5112/100555 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7008/131495 : ℚ); norm_num
    · show (0 : ℚ) < (5112/100555 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (7008/131495 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q19_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (5112/100555 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q19_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (81024/1709435 : ℚ) ≤ (7008/131495 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((7008/131495 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (81024/1709435 : ℚ) ≤ (5112/100555 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((5112/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q19_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (128/3921645 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q19) (γnew := (128/3921645 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 3)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3072/100555 : ℚ) else if p = 7 then (976/69615 : ℚ) else (32/487305 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3072/100555 : ℚ); norm_num
    · show (0 : ℚ) < (976/69615 : ℚ); norm_num
    · show (0 : ℚ) < (32/487305 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (3072/100555 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q19_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (976/69615 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q19_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (32/487305 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q19_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (128/3921645 : ℚ) ≤ (3072/100555 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3072/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (128/3921645 : ℚ) ≤ (976/69615 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((976/69615 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (128/3921645 : ℚ) ≤ (32/487305 : ℚ) - (1 / (13 : ℚ) ^ (3 + 2)) * ((32/487305 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (3 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have hc13 : e' 13 = 1 ∨ e' 13 = 2 ∨ e' 13 = 3 := by omega
    rcases hc13 with h13v|h13v|h13v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q19]
  · exact he

theorem w18gap_A1_7_13_17_q19_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (14464/266014385 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q19) (γnew := (14464/266014385 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (30336/920465 : ℚ) else if p = 7 then (6464/394485 : ℚ) else (32/487305 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (30336/920465 : ℚ); norm_num
    · show (0 : ℚ) < (6464/394485 : ℚ); norm_num
    · show (0 : ℚ) < (32/487305 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (30336/920465 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q19_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (6464/394485 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q19_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (32/487305 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q19_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (14464/266014385 : ℚ) ≤ (30336/920465 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((30336/920465 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (14464/266014385 : ℚ) ≤ (6464/394485 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((6464/394485 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (14464/266014385 : ℚ) ≤ (32/487305 : ℚ) - (1 / (17 : ℚ) ^ (2 + 2)) * ((32/487305 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (2 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have hc17 : e' 17 = 1 ∨ e' 17 = 2 := by omega
    rcases hc17 with h17v|h17v <;> rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_13_17_q19]
  · exact he

theorem w18gap_A1_7_13_17_q19_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (1408/131495 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q19) (γnew := (1408/131495 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (81024/1709435 : ℚ) else if p = 13 then (6464/394485 : ℚ) else (976/69615 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (81024/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (6464/394485 : ℚ); norm_num
    · show (0 : ℚ) < (976/69615 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (81024/1709435 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q19_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (6464/394485 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q19_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (976/69615 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q19_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1408/131495 : ℚ) ≤ (81024/1709435 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((81024/1709435 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (1408/131495 : ℚ) ≤ (6464/394485 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((6464/394485 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (1408/131495 : ℚ) ≤ (976/69615 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((976/69615 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q19_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (46464/1709435 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q19) (γnew := (46464/1709435 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (81024/1709435 : ℚ) else if p = 13 then (30336/920465 : ℚ) else (3072/100555 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (81024/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (30336/920465 : ℚ); norm_num
    · show (0 : ℚ) < (3072/100555 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (81024/1709435 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q19_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (30336/920465 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q19_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (3072/100555 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q19_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q19_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q19_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (46464/1709435 : ℚ) ≤ (81024/1709435 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((81024/1709435 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (46464/1709435 : ℚ) ≤ (30336/920465 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((30336/920465 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
    · show (46464/1709435 : ℚ) ≤ (3072/100555 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3072/100555 : ℚ) + (1 - w18delta_A1_7_13_17_q19)); norm_num [w18delta_A1_7_13_17_q19]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_13_17_q19_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (46464/1709435 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q19_7_13_17 he

theorem w18capgap_A1_7_13_17_q19_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (1408/131495 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q19_3_13_17 he

theorem w18capgap_A1_7_13_17_q19_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (14464/266014385 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q19_3_7_17 he

theorem w18capgap_A1_7_13_17_q19_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q19 ∨ 1 - w18delta_A1_7_13_17_q19 + (128/3921645 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q19_3_7_13 he

theorem w18win_A1_7_13_17_q19 {M' : ℕ} (hq : Nat.Prime 19) (hqM' : ¬19 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ))
    (hE52 : ((19 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (19 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 19 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q19) (γf := (fun p => if p = 3 then (46464/1709435 : ℚ) else if p = 7 then (1408/131495 : ℚ) else if p = 13 then (14464/266014385 : ℚ) else (128/3921645 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 13 then 2 else 2)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q19]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (46464/1709435 : ℚ); norm_num
    · show (0 : ℚ) < (1408/131495 : ℚ); norm_num
    · show (0 : ℚ) < (14464/266014385 : ℚ); norm_num
    · show (0 : ℚ) < (128/3921645 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q19_3 he
    · exact w18capgap_A1_7_13_17_q19_7 he
    · exact w18capgap_A1_7_13_17_q19_13 he
    · exact w18capgap_A1_7_13_17_q19_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q19_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q19_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q19_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q19_17 hv1 hv2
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

def w18delta_A1_7_11_q23 : ℚ := (1/231 : ℚ)
theorem w18LBgt_A1_7_11_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 4) :
    w18delta_A1_7_11_q23 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hvcases with hv|hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_11_q23]

theorem w18LBgt_A1_7_11_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_q23 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_q23]

theorem w18LBgt_A1_7_11_q23_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_q23 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_q23]

theorem w18LBle_A1_7_11_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 4) :
    w18delta_A1_7_11_q23 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hvcases with hv|hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_7_11_q23]

theorem w18LBle_A1_7_11_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_q23 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_q23]

theorem w18LBle_A1_7_11_q23_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_q23 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_q23]

theorem w18gap_A1_7_11_q23_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (4/18711 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 4) (δ := w18delta_A1_7_11_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_q23_3 hv1 hv2) hv
  have hγ : (4/18711 : ℚ) = w18delta_A1_7_11_q23 - 1 / (3 : ℚ) ^ (4 + 1) := by norm_num [w18delta_A1_7_11_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_q23_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (16/11319 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_q23_7 hv1 hv2) hv
  have hγ : (16/11319 : ℚ) = w18delta_A1_7_11_q23 - 1 / (7 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_q23_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (100/27951 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_q23_11 hv1 hv2) hv
  have hγ : (100/27951 : ℚ) = w18delta_A1_7_11_q23 - 1 / (11 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_q23_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (2/43659 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_q23) (γnew := (2/43659 : ℚ)) (LB := (fun p => if p = 3 then 4 else 2)) (B := (fun p => if p = 3 then 5 else 3)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (16/11319 : ℚ) else (4/18711 : ℚ)))
  · norm_num [w18delta_A1_7_11_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (16/11319 : ℚ); norm_num
    · show (0 : ℚ) < (4/18711 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (16/11319 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_q23_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (4/18711 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_q23_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2/43659 : ℚ) ≤ (16/11319 : ℚ) - (1 / (3 : ℚ) ^ (5 + 2)) * ((16/11319 : ℚ) + (1 - w18delta_A1_7_11_q23)); norm_num [w18delta_A1_7_11_q23]
    · show (2/43659 : ℚ) ≤ (4/18711 : ℚ) - (1 / (7 : ℚ) ^ (3 + 2)) * ((4/18711 : ℚ) + (1 - w18delta_A1_7_11_q23)); norm_num [w18delta_A1_7_11_q23]
  · intro e' he'
    have h3L : (4 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (5 : ℕ) := (he' 3 (by decide)).2
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (3 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 4 ∨ e' 3 = 5 := by omega
    have hc7 : e' 7 = 2 ∨ e' 7 = 3 := by omega
    rcases hc3 with h3v|h3v <;> rcases hc7 with h7v|h7v <;> rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_q23]
  · exact he

theorem w18gap_A1_7_11_q23_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (10/68607 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_q23) (γnew := (10/68607 : ℚ)) (LB := (fun p => if p = 3 then 4 else 2)) (B := (fun p => if p = 3 then 4 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (100/27951 : ℚ) else (4/18711 : ℚ)))
  · norm_num [w18delta_A1_7_11_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (100/27951 : ℚ); norm_num
    · show (0 : ℚ) < (4/18711 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (100/27951 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_q23_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (4/18711 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10/68607 : ℚ) ≤ (100/27951 : ℚ) - (1 / (3 : ℚ) ^ (4 + 2)) * ((100/27951 : ℚ) + (1 - w18delta_A1_7_11_q23)); norm_num [w18delta_A1_7_11_q23]
    · show (10/68607 : ℚ) ≤ (4/18711 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((4/18711 : ℚ) + (1 - w18delta_A1_7_11_q23)); norm_num [w18delta_A1_7_11_q23]
  · intro e' he'
    have h3L : (4 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (4 : ℕ) := (he' 3 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 4 := by omega
    have h11v : e' 11 = 2 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_7_11_q23]
  · exact he

theorem w18gap_A1_7_11_q23_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (130/195657 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_q23) (γnew := (130/195657 : ℚ)) (LB := (fun p => if p = 7 then 2 else 2)) (B := (fun p => if p = 7 then 2 else 2)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (100/27951 : ℚ) else (16/11319 : ℚ)))
  · norm_num [w18delta_A1_7_11_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (100/27951 : ℚ); norm_num
    · show (0 : ℚ) < (16/11319 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (100/27951 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_q23_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (16/11319 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (130/195657 : ℚ) ≤ (100/27951 : ℚ) - (1 / (7 : ℚ) ^ (2 + 2)) * ((100/27951 : ℚ) + (1 - w18delta_A1_7_11_q23)); norm_num [w18delta_A1_7_11_q23]
    · show (130/195657 : ℚ) ≤ (16/11319 : ℚ) - (1 / (11 : ℚ) ^ (2 + 2)) * ((16/11319 : ℚ) + (1 - w18delta_A1_7_11_q23)); norm_num [w18delta_A1_7_11_q23]
  · intro e' he'
    have h7L : (2 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (2 : ℕ) := (he' 7 (by decide)).2
    have h11L : (2 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (2 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h7v : e' 7 = 2 := by omega
    have h11v : e' 11 = 2 := by omega
    rw [h7v,h11v] <;> norm_num [w18delta_A1_7_11_q23]
  · exact he

theorem w18capgap_A1_7_11_q23_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (130/195657 : ℚ) ≤ w15Pi (({3,7,11} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_q23_7_11 he

theorem w18capgap_A1_7_11_q23_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (10/68607 : ℚ) ≤ w15Pi (({3,7,11} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_q23_3_11 he

theorem w18capgap_A1_7_11_q23_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_q23 ∨ 1 - w18delta_A1_7_11_q23 + (2/43659 : ℚ) ≤ w15Pi (({3,7,11} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_q23_3_7 he

theorem w18win_A1_7_11_q23 {M' : ℕ} (hq : Nat.Prime 23) (hqM' : ¬23 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11} : Finset ℕ))
    (hE0 : 0 ≤ ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ))
    (hE52 : ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 23 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11}) (Iinf := ∏ p ∈ ({3,7,11} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_q23) (γf := (fun p => if p = 3 then (130/195657 : ℚ) else if p = 7 then (10/68607 : ℚ) else (2/43659 : ℚ))) (LBf := (fun p => if p = 3 then 4 else if p = 7 then 2 else 2)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 3 else 3)) (MOf := fun e => ∏ p ∈ {3,7,11}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (130/195657 : ℚ); norm_num
    · show (0 : ℚ) < (10/68607 : ℚ); norm_num
    · show (0 : ℚ) < (2/43659 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18capgap_A1_7_11_q23_3 he
    · exact w18capgap_A1_7_11_q23_7 he
    · exact w18capgap_A1_7_11_q23_11 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBle_A1_7_11_q23_3 hv1 hv2
    · exact w18LBle_A1_7_11_q23_7 hv1 hv2
    · exact w18LBle_A1_7_11_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7,11}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7,11}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (4 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_11_13_q23 : ℚ := (81/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q23 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q23_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q23 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q23_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q23 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_13_q23 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_13_q23]

theorem w18gap_A1_7_11_13_q23_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (424/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q23_7 hv1 hv2) hv
  have hγ : (424/7007 : ℚ) = w18delta_A1_7_11_13_q23 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q23_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (800/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q23_11 hv1 hv2) hv
  have hγ : (800/11011 : ℚ) = w18delta_A1_7_11_13_q23 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q23_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (976/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q23_13 hv1 hv2) hv
  have hγ : (976/13013 : ℚ) = w18delta_A1_7_11_13_q23 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q23_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (4040/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q23) (γnew := (4040/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (800/11011 : ℚ) else (424/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (800/11011 : ℚ); norm_num
    · show (0 : ℚ) < (424/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (800/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q23_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (424/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4040/77077 : ℚ) ≤ (800/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((800/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
    · show (4040/77077 : ℚ) ≤ (424/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((424/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q23_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (712/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q23) (γnew := (712/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (976/13013 : ℚ) else (424/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (976/13013 : ℚ); norm_num
    · show (0 : ℚ) < (424/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (976/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q23_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (424/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (712/13013 : ℚ) ≤ (976/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((976/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
    · show (712/13013 : ℚ) ≤ (424/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((424/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q23_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (9560/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q23) (γnew := (9560/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (976/13013 : ℚ) else (800/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (976/13013 : ℚ); norm_num
    · show (0 : ℚ) < (800/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (976/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q23_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (800/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q23_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q23_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (9560/143143 : ℚ) ≤ (976/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((976/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
    · show (9560/143143 : ℚ) ≤ (800/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((800/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q23_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (6680/143143 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q23) (γnew := (6680/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (9560/143143 : ℚ) else if p = 11 then (712/13013 : ℚ) else (4040/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (9560/143143 : ℚ); norm_num
    · show (0 : ℚ) < (712/13013 : ℚ); norm_num
    · show (0 : ℚ) < (4040/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (9560/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q23_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (712/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q23_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (4040/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q23_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q23_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6680/143143 : ℚ) ≤ (9560/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((9560/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
    · show (6680/143143 : ℚ) ≤ (712/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((712/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
    · show (6680/143143 : ℚ) ≤ (4040/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4040/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q23)); norm_num [w18delta_A1_7_11_13_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q23_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q23 ∨ 1 - w18delta_A1_7_11_13_q23 + (6680/143143 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q23_7_11_13 he

theorem w18win_A1_7_11_13_q23 {M' : ℕ} (hq : Nat.Prime 23) (hqM' : ¬23 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ))
    (hE52 : ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,13}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q23) (γ := (6680/143143 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q23]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_13_q23_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_13_q23_3 hv1 hv2
  · have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_11_17_q23 : ℚ := (247/3927 : ℚ)
theorem w18LBgt_A1_7_11_17_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q23 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q23]

theorem w18LBgt_A1_7_11_17_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q23 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q23_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q23 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q23_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q23 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_11_17_q23 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_11_17_q23]

theorem w18LBle_A1_7_11_17_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q23 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q23_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q23 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q23_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q23 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q23_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (914/35343 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_11_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q23_3 hv1 hv2) hv
  have hγ : (914/35343 : ℚ) = w18delta_A1_7_11_17_q23 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_11_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q23_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1168/27489 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q23_7 hv1 hv2) hv
  have hγ : (1168/27489 : ℚ) = w18delta_A1_7_11_17_q23 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q23_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2360/43197 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q23_11 hv1 hv2) hv
  have hγ : (2360/43197 : ℚ) = w18delta_A1_7_11_17_q23 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q23_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (3968/66759 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q23_17 hv1 hv2) hv
  have hγ : (3968/66759 : ℚ) = w18delta_A1_7_11_17_q23 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q23_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (512/82467 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_11_17_q23) (γnew := (512/82467 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1168/27489 : ℚ) else (914/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1168/27489 : ℚ); norm_num
    · show (0 : ℚ) < (914/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1168/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q23_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (914/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (512/82467 : ℚ) ≤ (1168/27489 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1168/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (512/82467 : ℚ) ≤ (914/35343 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((914/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_11_17_q23]
  · exact he

theorem w18gap_A1_7_11_17_q23_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2320/129591 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_7_11_17_q23) (γnew := (2320/129591 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (2360/43197 : ℚ) else (914/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2360/43197 : ℚ); norm_num
    · show (0 : ℚ) < (914/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2360/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q23_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (914/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2320/129591 : ℚ) ≤ (2360/43197 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((2360/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (2320/129591 : ℚ) ≤ (914/35343 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((914/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q23_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1504/66759 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_11_17_q23) (γnew := (1504/66759 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (3968/66759 : ℚ) else (914/35343 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3968/66759 : ℚ); norm_num
    · show (0 : ℚ) < (914/35343 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (3968/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q23_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (914/35343 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_11_17_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1504/66759 : ℚ) ≤ (3968/66759 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((3968/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (1504/66759 : ℚ) ≤ (914/35343 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((914/35343 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q23_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (10400/302379 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q23) (γnew := (10400/302379 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2360/43197 : ℚ) else (1168/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2360/43197 : ℚ); norm_num
    · show (0 : ℚ) < (1168/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2360/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q23_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1168/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (10400/302379 : ℚ) ≤ (2360/43197 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((2360/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (10400/302379 : ℚ) ≤ (1168/27489 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1168/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q23_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (18272/467313 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q23) (γnew := (18272/467313 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (3968/66759 : ℚ) else (1168/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3968/66759 : ℚ); norm_num
    · show (0 : ℚ) < (1168/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (3968/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q23_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1168/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (18272/467313 : ℚ) ≤ (3968/66759 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((3968/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (18272/467313 : ℚ) ≤ (1168/27489 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1168/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q23_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (37600/734349 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q23) (γnew := (37600/734349 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (3968/66759 : ℚ) else (2360/43197 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3968/66759 : ℚ); norm_num
    · show (0 : ℚ) < (2360/43197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (3968/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q23_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2360/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q23_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (37600/734349 : ℚ) ≤ (3968/66759 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((3968/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (37600/734349 : ℚ) ≤ (2360/43197 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2360/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q23_3_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,11} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1120/203643 : ℚ) ≤ w15Pi {3,7,11} e := by
  apply w15_gap_step (S := {3,7,11}) (δ := w18delta_A1_7_11_17_q23) (γnew := (1120/203643 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (10400/302379 : ℚ) else if p = 7 then (2320/129591 : ℚ) else (512/82467 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (10400/302379 : ℚ); norm_num
    · show (0 : ℚ) < (2320/129591 : ℚ); norm_num
    · show (0 : ℚ) < (512/82467 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,11} : Finset ℕ).erase 3 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (10400/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q23_7_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 7 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2320/129591 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q23_3_11 he'
    · have hS : ({3,7,11} : Finset ℕ).erase 11 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (512/82467 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q23_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1120/203643 : ℚ) ≤ (10400/302379 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((10400/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (1120/203643 : ℚ) ≤ (2320/129591 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((2320/129591 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (1120/203643 : ℚ) ≤ (512/82467 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((512/82467 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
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
    rw [h3v,h7v,h11v] <;> norm_num [w18delta_A1_7_11_17_q23]
  · exact he

theorem w18gap_A1_7_11_17_q23_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1376/467313 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_11_17_q23) (γnew := (1376/467313 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (18272/467313 : ℚ) else if p = 7 then (1504/66759 : ℚ) else (512/82467 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (18272/467313 : ℚ); norm_num
    · show (0 : ℚ) < (1504/66759 : ℚ); norm_num
    · show (0 : ℚ) < (512/82467 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (18272/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q23_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1504/66759 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q23_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (512/82467 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_11_17_q23_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1376/467313 : ℚ) ≤ (18272/467313 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((18272/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (1376/467313 : ℚ) ≤ (1504/66759 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((1504/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (1376/467313 : ℚ) ≤ (512/82467 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((512/82467 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (1 : ℕ) := (he' 17 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    have h17v : e' 17 = 1 := by omega
    rw [h3v,h7v,h17v] <;> norm_num [w18delta_A1_7_11_17_q23]
  · exact he

theorem w18gap_A1_7_11_17_q23_3_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11,17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (10720/734349 : ℚ) ≤ w15Pi {3,11,17} e := by
  apply w15_gap_step (S := {3,11,17}) (δ := w18delta_A1_7_11_17_q23) (γnew := (10720/734349 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (37600/734349 : ℚ) else if p = 11 then (1504/66759 : ℚ) else (2320/129591 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (37600/734349 : ℚ); norm_num
    · show (0 : ℚ) < (1504/66759 : ℚ); norm_num
    · show (0 : ℚ) < (2320/129591 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (37600/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q23_11_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1504/66759 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_11_17_q23_3_17 he'
    · have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (2320/129591 : ℚ) ≤ w15Pi {3,11} e'
      exact w18gap_A1_7_11_17_q23_3_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (10720/734349 : ℚ) ≤ (37600/734349 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((37600/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (10720/734349 : ℚ) ≤ (1504/66759 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1504/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (10720/734349 : ℚ) ≤ (2320/129591 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2320/129591 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q23_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (159520/5140443 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q23) (γnew := (159520/5140443 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (37600/734349 : ℚ) else if p = 11 then (18272/467313 : ℚ) else (10400/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (37600/734349 : ℚ); norm_num
    · show (0 : ℚ) < (18272/467313 : ℚ); norm_num
    · show (0 : ℚ) < (10400/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (37600/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q23_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (18272/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q23_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (10400/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q23_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (159520/5140443 : ℚ) ≤ (37600/734349 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((37600/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (159520/5140443 : ℚ) ≤ (18272/467313 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((18272/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
    · show (159520/5140443 : ℚ) ≤ (10400/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((10400/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q23)); norm_num [w18delta_A1_7_11_17_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q23_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (159520/5140443 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q23_7_11_17 he

theorem w18capgap_A1_7_11_17_q23_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (10720/734349 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 7 = {3,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q23_3_11_17 he

theorem w18capgap_A1_7_11_17_q23_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1376/467313 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 11 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q23_3_7_17 he

theorem w18capgap_A1_7_11_17_q23_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_11_17_q23 ∨ 1 - w18delta_A1_7_11_17_q23 + (1120/203643 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 17 = {3,7,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q23_3_7_11 he

theorem w18win_A1_7_11_17_q23 {M' : ℕ} (hq : Nat.Prime 23) (hqM' : ¬23 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ))
    (hE52 : ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 23 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,11,17}) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q23) (γf := (fun p => if p = 3 then (159520/5140443 : ℚ) else if p = 7 then (10720/734349 : ℚ) else if p = 11 then (1376/467313 : ℚ) else (1120/203643 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 1 else if p = 11 then 1 else 0)) (MOf := fun e => ∏ p ∈ {3,7,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (159520/5140443 : ℚ); norm_num
    · show (0 : ℚ) < (10720/734349 : ℚ); norm_num
    · show (0 : ℚ) < (1376/467313 : ℚ); norm_num
    · show (0 : ℚ) < (1120/203643 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_11_17_q23_3 he
    · exact w18capgap_A1_7_11_17_q23_7 he
    · exact w18capgap_A1_7_11_17_q23_11 he
    · exact w18capgap_A1_7_11_17_q23_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_11_17_q23_3 hv1 hv2
    · exact w18LBle_A1_7_11_17_q23_7 hv1 hv2
    · exact w18LBle_A1_7_11_17_q23_11 hv1 hv2
    · exact w18LBle_A1_7_11_17_q23_17 hv1 hv2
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

def w18delta_A1_7_13_17_q23 : ℚ := (75/1547 : ℚ)
theorem w18LBgt_A1_7_13_17_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q23 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q23]

theorem w18LBgt_A1_7_13_17_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q23 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q23_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q23 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q23_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q23 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q23_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_13_17_q23 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_13_17_q23]

theorem w18LBle_A1_7_13_17_q23_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q23 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q23_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q23 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q23_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q23 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q23_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (478/41769 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_13_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q23_3 hv1 hv2) hv
  have hγ : (478/41769 : ℚ) = w18delta_A1_7_13_17_q23 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_13_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q23_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (304/10829 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q23_7 hv1 hv2) hv
  have hγ : (304/10829 : ℚ) = w18delta_A1_7_13_17_q23 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q23_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (856/20111 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q23_13 hv1 hv2) hv
  have hγ : (856/20111 : ℚ) = w18delta_A1_7_13_17_q23 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q23_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1184/26299 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q23) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q23_17 hv1 hv2) hv
  have hγ : (1184/26299 : ℚ) = w18delta_A1_7_13_17_q23 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q23]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q23_3_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1964/227409 : ℚ) ≤ w15Pi {3,7} e := by
  apply w15_gap_step (S := {3,7}) (δ := w18delta_A1_7_13_17_q23) (γnew := (1964/227409 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (304/10829 : ℚ) else (478/41769 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (304/10829 : ℚ); norm_num
    · show (0 : ℚ) < (478/41769 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (304/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q23_7 he'
    · have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (478/41769 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1964/227409 : ℚ) ≤ (304/10829 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((304/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (1964/227409 : ℚ) ≤ (478/41769 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((478/41769 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h7v : e' 7 = 1 := by omega
    rw [h3v,h7v] <;> norm_num [w18delta_A1_7_13_17_q23]
  · exact he

theorem w18gap_A1_7_13_17_q23_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (80/13923 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_7_13_17_q23) (γnew := (80/13923 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (856/20111 : ℚ) else (478/41769 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (856/20111 : ℚ); norm_num
    · show (0 : ℚ) < (478/41769 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (856/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q23_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (478/41769 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (80/13923 : ℚ) ≤ (856/20111 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((856/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (80/13923 : ℚ) ≤ (478/41769 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((478/41769 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q23_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (640/78897 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_7_13_17_q23) (γnew := (640/78897 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1184/26299 : ℚ) else (478/41769 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1184/26299 : ℚ); norm_num
    · show (0 : ℚ) < (478/41769 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1184/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q23_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (478/41769 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_7_13_17_q23_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (640/78897 : ℚ) ≤ (1184/26299 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1184/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (640/78897 : ℚ) ≤ (478/41769 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((478/41769 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q23_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (64/2873 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q23) (γnew := (64/2873 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (856/20111 : ℚ) else (304/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (856/20111 : ℚ); norm_num
    · show (0 : ℚ) < (304/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (856/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q23_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (304/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (64/2873 : ℚ) ≤ (856/20111 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((856/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (64/2873 : ℚ) ≤ (304/10829 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((304/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q23_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (4544/184093 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q23) (γnew := (4544/184093 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (1184/26299 : ℚ) else (304/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1184/26299 : ℚ); norm_num
    · show (0 : ℚ) < (304/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1184/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q23_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (304/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q23_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (4544/184093 : ℚ) ≤ (1184/26299 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((1184/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (4544/184093 : ℚ) ≤ (304/10829 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((304/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q23_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (13376/341887 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q23) (γnew := (13376/341887 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (1184/26299 : ℚ) else (856/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1184/26299 : ℚ); norm_num
    · show (0 : ℚ) < (856/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1184/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q23_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (856/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q23_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (13376/341887 : ℚ) ≤ (1184/26299 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1184/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (13376/341887 : ℚ) ≤ (856/20111 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((856/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q23_3_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,13} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (32/10829 : ℚ) ≤ w15Pi {3,7,13} e := by
  apply w15_gap_step (S := {3,7,13}) (δ := w18delta_A1_7_13_17_q23) (γnew := (32/10829 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 3 else if p = 7 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (64/2873 : ℚ) else if p = 7 then (80/13923 : ℚ) else (1964/227409 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (64/2873 : ℚ); norm_num
    · show (0 : ℚ) < (80/13923 : ℚ); norm_num
    · show (0 : ℚ) < (1964/227409 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,13} : Finset ℕ).erase 3 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (64/2873 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q23_7_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 7 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (80/13923 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q23_3_13 he'
    · have hS : ({3,7,13} : Finset ℕ).erase 13 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1964/227409 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q23_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (32/10829 : ℚ) ≤ (64/2873 : ℚ) - (1 / (3 : ℚ) ^ (3 + 2)) * ((64/2873 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (32/10829 : ℚ) ≤ (80/13923 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((80/13923 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (32/10829 : ℚ) ≤ (1964/227409 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((1964/227409 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (3 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (1 : ℕ) := (he' 13 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hc3 : e' 3 = 2 ∨ e' 3 = 3 := by omega
    have h7v : e' 7 = 1 := by omega
    have h13v : e' 13 = 1 := by omega
    rcases hc3 with h3v|h3v <;> rw [h3v,h7v,h13v] <;> norm_num [w18delta_A1_7_13_17_q23]
  · exact he

theorem w18gap_A1_7_13_17_q23_3_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,7,17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (6848/1288651 : ℚ) ≤ w15Pi {3,7,17} e := by
  apply w15_gap_step (S := {3,7,17}) (δ := w18delta_A1_7_13_17_q23) (γnew := (6848/1288651 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 7 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 7 then 1 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (4544/184093 : ℚ) else if p = 7 then (640/78897 : ℚ) else (1964/227409 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (4544/184093 : ℚ); norm_num
    · show (0 : ℚ) < (640/78897 : ℚ); norm_num
    · show (0 : ℚ) < (1964/227409 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (4544/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q23_7_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 7 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (640/78897 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q23_3_17 he'
    · have hS : ({3,7,17} : Finset ℕ).erase 17 = {3,7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,7} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (1964/227409 : ℚ) ≤ w15Pi {3,7} e'
      exact w18gap_A1_7_13_17_q23_3_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6848/1288651 : ℚ) ≤ (4544/184093 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((4544/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (6848/1288651 : ℚ) ≤ (640/78897 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((640/78897 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (6848/1288651 : ℚ) ≤ (1964/227409 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1964/227409 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q23_3_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13,17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (64/26299 : ℚ) ≤ w15Pi {3,13,17} e := by
  apply w15_gap_step (S := {3,13,17}) (δ := w18delta_A1_7_13_17_q23) (γnew := (64/26299 : ℚ)) (LB := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (B := (fun p => if p = 3 then 2 else if p = 13 then 1 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (13376/341887 : ℚ) else if p = 13 then (640/78897 : ℚ) else (80/13923 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (13376/341887 : ℚ); norm_num
    · show (0 : ℚ) < (640/78897 : ℚ); norm_num
    · show (0 : ℚ) < (80/13923 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (13376/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q23_13_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (640/78897 : ℚ) ≤ w15Pi {3,17} e'
      exact w18gap_A1_7_13_17_q23_3_17 he'
    · have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3,13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (80/13923 : ℚ) ≤ w15Pi {3,13} e'
      exact w18gap_A1_7_13_17_q23_3_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (64/26299 : ℚ) ≤ (13376/341887 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((13376/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (64/26299 : ℚ) ≤ (640/78897 : ℚ) - (1 / (13 : ℚ) ^ (1 + 2)) * ((640/78897 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (64/26299 : ℚ) ≤ (80/13923 : ℚ) - (1 / (17 : ℚ) ^ (1 + 2)) * ((80/13923 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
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
    rw [h3v,h13v,h17v] <;> norm_num [w18delta_A1_7_13_17_q23]
  · exact he

theorem w18gap_A1_7_13_17_q23_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (6464/341887 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q23) (γnew := (6464/341887 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 1 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (13376/341887 : ℚ) else if p = 13 then (4544/184093 : ℚ) else (64/2873 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (13376/341887 : ℚ); norm_num
    · show (0 : ℚ) < (4544/184093 : ℚ); norm_num
    · show (0 : ℚ) < (64/2873 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (13376/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q23_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (4544/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q23_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (64/2873 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q23_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q23_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q23_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (6464/341887 : ℚ) ≤ (13376/341887 : ℚ) - (1 / (7 : ℚ) ^ (1 + 2)) * ((13376/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (6464/341887 : ℚ) ≤ (4544/184093 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4544/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
    · show (6464/341887 : ℚ) ≤ (64/2873 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((64/2873 : ℚ) + (1 - w18delta_A1_7_13_17_q23)); norm_num [w18delta_A1_7_13_17_q23]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (1 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_13_17_q23_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (6464/341887 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q23_7_13_17 he

theorem w18capgap_A1_7_13_17_q23_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (64/26299 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 7) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 7 = {3,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q23_3_13_17 he

theorem w18capgap_A1_7_13_17_q23_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (6848/1288651 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 13 = {3,7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q23_3_7_17 he

theorem w18capgap_A1_7_13_17_q23_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_7_13_17_q23 ∨ 1 - w18delta_A1_7_13_17_q23 + (32/10829 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 17 = {3,7,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q23_3_7_13 he

theorem w18win_A1_7_13_17_q23 {M' : ℕ} (hq : Nat.Prime 23) (hqM' : ¬23 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ))
    (hE52 : ((23 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (23 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 23 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7,13,17}) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q23) (γf := (fun p => if p = 3 then (6464/341887 : ℚ) else if p = 7 then (64/26299 : ℚ) else if p = 13 then (6848/1288651 : ℚ) else (32/10829 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 7 then 2 else if p = 13 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,7,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (6464/341887 : ℚ); norm_num
    · show (0 : ℚ) < (64/26299 : ℚ); norm_num
    · show (0 : ℚ) < (6848/1288651 : ℚ); norm_num
    · show (0 : ℚ) < (32/10829 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18capgap_A1_7_13_17_q23_3 he
    · exact w18capgap_A1_7_13_17_q23_7 he
    · exact w18capgap_A1_7_13_17_q23_13 he
    · exact w18capgap_A1_7_13_17_q23_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBle_A1_7_13_17_q23_3 hv1 hv2
    · exact w18LBle_A1_7_13_17_q23_7 hv1 hv2
    · exact w18LBle_A1_7_13_17_q23_13 hv1 hv2
    · exact w18LBle_A1_7_13_17_q23_17 hv1 hv2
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
theorem w18_windowQ_betaA_q19_23 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) → (77 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    q ∈ ([19,23] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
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
  · -- q = 19
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (19 : ℚ) / ((19 : ℚ) + 1)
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
        exact hgr M 19 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q19 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q19 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_7_11_q19 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q19 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
  · -- q = 23
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (23 : ℚ) / ((23 : ℚ) + 1)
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
        exact hgr M 23 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_11_13_q23 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q23 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_11_q23 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_7_13_17_q23 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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