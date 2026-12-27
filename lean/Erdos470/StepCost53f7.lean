import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaB_5_7)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualB_f7` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualB_f7 : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,11,17} : Finset ℕ), 5), (({3,11,19} : Finset ℕ), 5), (({3,17,19} : Finset ℕ), 5), (({3,11,17} : Finset ℕ), 7), (({3,11,17,23} : Finset ℕ), 7), (({3,11,19,23} : Finset ℕ), 7), (({3,17,19,23} : Finset ℕ), 7), (({3,11,17,19,23} : Finset ℕ), 13), (({3,11,17,19,23} : Finset ℕ), 29)]) →
      (75 : ℤ) ≤ slack (M * q) D


def w18delta_B_3_11_17_19_q5 : ℚ := (353/3553 : ℚ)
theorem w18LBgt_B_3_11_17_19_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_q5_19 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_q5 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_17_19_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_B_3_11_17_19_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_B_3_11_17_19_q5]

theorem w18gap_B_3_11_17_19_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (3560/39083 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_q5_11 hv1 hv2) hv
  have hγ : (3560/39083 : ℚ) = w18delta_B_3_11_17_19_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (5792/60401 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_q5_17 hv1 hv2) hv
  have hγ : (5792/60401 : ℚ) = w18delta_B_3_11_17_19_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_q5_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (6520/67507 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_q5_19 hv1 hv2) hv
  have hγ : (6520/67507 : ℚ) = w18delta_B_3_11_17_19_q5 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_q5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (58240/664411 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_B_3_11_17_19_q5) (γnew := (58240/664411 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (5792/60401 : ℚ) else (3560/39083 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5792/60401 : ℚ); norm_num
    · show (0 : ℚ) < (3560/39083 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (5792/60401 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_q5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (3560/39083 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (58240/664411 : ℚ) ≤ (5792/60401 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((5792/60401 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
    · show (58240/664411 : ℚ) ≤ (3560/39083 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3560/39083 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_q5_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (65600/742577 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w18delta_B_3_11_17_19_q5) (γnew := (65600/742577 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (6520/67507 : ℚ) else (3560/39083 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6520/67507 : ℚ); norm_num
    · show (0 : ℚ) < (3560/39083 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (6520/67507 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_q5_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (3560/39083 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (65600/742577 : ℚ) ≤ (6520/67507 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((6520/67507 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
    · show (65600/742577 : ℚ) ≤ (3560/39083 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3560/39083 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_q5_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (106880/1147619 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w18delta_B_3_11_17_19_q5) (γnew := (106880/1147619 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (6520/67507 : ℚ) else (5792/60401 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (6520/67507 : ℚ); norm_num
    · show (0 : ℚ) < (5792/60401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (6520/67507 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_q5_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (5792/60401 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_q5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (106880/1147619 : ℚ) ≤ (6520/67507 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((6520/67507 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
    · show (106880/1147619 : ℚ) ≤ (5792/60401 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((5792/60401 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_q5_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (1072000/12623809 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w18delta_B_3_11_17_19_q5) (γnew := (1072000/12623809 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (106880/1147619 : ℚ) else if p = 17 then (65600/742577 : ℚ) else (58240/664411 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (106880/1147619 : ℚ); norm_num
    · show (0 : ℚ) < (65600/742577 : ℚ); norm_num
    · show (0 : ℚ) < (58240/664411 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (106880/1147619 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_11_17_19_q5_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (65600/742577 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_17_19_q5_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (58240/664411 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_19_q5_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1072000/12623809 : ℚ) ≤ (106880/1147619 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((106880/1147619 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
    · show (1072000/12623809 : ℚ) ≤ (65600/742577 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((65600/742577 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
    · show (1072000/12623809 : ℚ) ≤ (58240/664411 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((58240/664411 : ℚ) + (1 - w18delta_B_3_11_17_19_q5)); norm_num [w18delta_B_3_11_17_19_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_17_19_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17,19} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,17,19} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_17_19_q5 ∨ 1 - w18delta_B_3_11_17_19_q5 + (1072000/12623809 : ℚ) ≤ w15Pi (({3,11,17,19} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_17_19_q5_11_17_19 he

theorem w18win_B_3_11_17_19_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,17,19} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,17,19}) (p := 3) (Iinf := ∏ p ∈ ({3,11,17,19} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_17_19_q5) (γ := (1072000/12623809 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_17_19_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_17_19_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_17_19_q5_3 hv1 hv2
  · have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_11_17_19_23_q5 : ℚ := (1029/7429 : ℚ)
theorem w18LBgt_B_3_11_17_19_23_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_23_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_23_q5_19 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q5 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_23_q5_23 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q5 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_17_19_23_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_B_3_11_17_19_23_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (117080/898909 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2) hv
  have hγ : (117080/898909 : ℚ) = w18delta_B_3_11_17_19_23_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (17056/126293 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2) hv
  have hγ : (17056/126293 : ℚ) = w18delta_B_3_11_17_19_23_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q5_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (19160/141151 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2) hv
  have hγ : (19160/141151 : ℚ) = w18delta_B_3_11_17_19_23_q5 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q5_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (23344/170867 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2) hv
  have hγ : (23344/170867 : ℚ) = w18delta_B_3_11_17_19_23_q5 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (1937920/15281453 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (17056/126293 : ℚ) else (117080/898909 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_23_q5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1937920/15281453 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((17056/126293 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (1937920/15281453 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((117080/898909 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (2177600/17079271 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (19160/141151 : ℚ) else (117080/898909 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_23_q5_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2177600/17079271 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((19160/141151 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (2177600/17079271 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((117080/898909 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (241280/1879537 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (23344/170867 : ℚ) else (117080/898909 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (117080/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_19_23_q5_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (117080/898909 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (241280/1879537 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((23344/170867 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (241280/1879537 : ℚ) ≤ (117080/898909 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((117080/898909 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (317440/2399567 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (19160/141151 : ℚ) else (17056/126293 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_23_q5_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_23_q5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (317440/2399567 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((19160/141151 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (317440/2399567 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((17056/126293 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (386816/2904739 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (23344/170867 : ℚ) else (17056/126293 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (17056/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_19_23_q5_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (17056/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_23_q5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (386816/2904739 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((23344/170867 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (386816/2904739 : ℚ) ≤ (17056/126293 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((17056/126293 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (434560/3246473 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 19 then (23344/170867 : ℚ) else (19160/141151 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (23344/170867 : ℚ); norm_num
    · show (0 : ℚ) < (19160/141151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (23344/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_19_23_q5_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (19160/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_23_q5_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (434560/3246473 : ℚ) ≤ (23344/170867 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((23344/170867 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (434560/3246473 : ℚ) ≤ (19160/141151 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((19160/141151 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (36025600/290347607 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (36025600/290347607 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (317440/2399567 : ℚ) else if p = 17 then (2177600/17079271 : ℚ) else (1937920/15281453 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (317440/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (2177600/17079271 : ℚ); norm_num
    · show (0 : ℚ) < (1937920/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_11_17_19_23_q5_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_17_19_23_q5_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_19_23_q5_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (36025600/290347607 : ℚ) ≤ (317440/2399567 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((317440/2399567 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (36025600/290347607 : ℚ) ≤ (2177600/17079271 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2177600/17079271 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (36025600/290347607 : ℚ) ≤ (1937920/15281453 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1937920/15281453 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (3992320/31952129 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (3992320/31952129 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (386816/2904739 : ℚ) else if p = 17 then (241280/1879537 : ℚ) else (1937920/15281453 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (386816/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (241280/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (1937920/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w18gap_B_3_11_17_19_23_q5_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w18gap_B_3_11_17_19_23_q5_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (1937920/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_19_23_q5_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (3992320/31952129 : ℚ) ≤ (386816/2904739 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((386816/2904739 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (3992320/31952129 : ℚ) ≤ (241280/1879537 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((241280/1879537 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (3992320/31952129 : ℚ) ≤ (1937920/15281453 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1937920/15281453 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (4486400/35711203 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (4486400/35711203 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (434560/3246473 : ℚ) else if p = 19 then (241280/1879537 : ℚ) else (2177600/17079271 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (434560/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (241280/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (2177600/17079271 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w18gap_B_3_11_17_19_23_q5_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (241280/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w18gap_B_3_11_17_19_23_q5_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (2177600/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_17_19_23_q5_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4486400/35711203 : ℚ) ≤ (434560/3246473 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((434560/3246473 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (4486400/35711203 : ℚ) ≤ (241280/1879537 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((241280/1879537 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (4486400/35711203 : ℚ) ≤ (2177600/17079271 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((2177600/17079271 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (7197440/55190041 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (7197440/55190041 : ℚ)) (LB := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (434560/3246473 : ℚ) else if p = 19 then (386816/2904739 : ℚ) else (317440/2399567 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (434560/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (386816/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (317440/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (434560/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w18gap_B_3_11_17_19_23_q5_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (386816/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w18gap_B_3_11_17_19_23_q5_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (317440/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_11_17_19_23_q5_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (7197440/55190041 : ℚ) ≤ (434560/3246473 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((434560/3246473 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (7197440/55190041 : ℚ) ≤ (386816/2904739 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((386816/2904739 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (7197440/55190041 : ℚ) ≤ (317440/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((317440/2399567 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q5_11_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (74195200/607090451 : ℚ) ≤ w15Pi {11,17,19,23} e := by
  apply w15_gap_step (S := {11,17,19,23}) (δ := w18delta_B_3_11_17_19_23_q5) (γnew := (74195200/607090451 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (7197440/55190041 : ℚ) else if p = 17 then (4486400/35711203 : ℚ) else if p = 19 then (3992320/31952129 : ℚ) else (36025600/290347607 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (7197440/55190041 : ℚ); norm_num
    · show (0 : ℚ) < (4486400/35711203 : ℚ); norm_num
    · show (0 : ℚ) < (3992320/31952129 : ℚ); norm_num
    · show (0 : ℚ) < (36025600/290347607 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({11,17,19,23} : Finset ℕ).erase 11 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (7197440/55190041 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w18gap_B_3_11_17_19_23_q5_17_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 17 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (4486400/35711203 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w18gap_B_3_11_17_19_23_q5_11_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 19 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (3992320/31952129 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w18gap_B_3_11_17_19_23_q5_11_17_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 23 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (36025600/290347607 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w18gap_B_3_11_17_19_23_q5_11_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (74195200/607090451 : ℚ) ≤ (7197440/55190041 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((7197440/55190041 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (74195200/607090451 : ℚ) ≤ (4486400/35711203 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4486400/35711203 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (74195200/607090451 : ℚ) ≤ (3992320/31952129 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3992320/31952129 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
    · show (74195200/607090451 : ℚ) ≤ (36025600/290347607 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((36025600/290347607 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q5)); norm_num [w18delta_B_3_11_17_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_17_19_23_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17,19,23} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,17,19,23} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_17_19_23_q5 ∨ 1 - w18delta_B_3_11_17_19_23_q5 + (74195200/607090451 : ℚ) ≤ w15Pi (({3,11,17,19,23} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,17,19,23} : Finset ℕ).erase 3 = {11,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_17_19_23_q5_11_17_19_23 he

theorem w18win_B_3_11_17_19_23_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,17,19,23} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,17,19,23}) (p := 3) (Iinf := ∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_17_19_23_q5) (γ := (74195200/607090451 : ℚ)) (LBp := 1) (capp := 0) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_17_19_23_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_17_19_23_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_17_19_23_q5_3 hv1 hv2
  · have hS : ({3,11,17,19,23} : Finset ℕ).erase 3 = {11,17,19,23} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_11_17_23_q5 : ℚ := (319/3519 : ℚ)
theorem w18LBgt_B_3_11_17_23_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_23_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_23_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_23_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_23_q5_23 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_23_q5 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_17_23_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_B_3_11_17_23_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_B_3_11_17_23_q5]

theorem w18gap_B_3_11_17_23_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (35080/425799 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_23_q5_11 hv1 hv2) hv
  have hγ : (35080/425799 : ℚ) = w18delta_B_3_11_17_23_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_23_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (5216/59823 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_23_q5_17 hv1 hv2) hv
  have hγ : (5216/59823 : ℚ) = w18delta_B_3_11_17_23_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_23_q5_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {23} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (7184/80937 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_23_q5_23 hv1 hv2) hv
  have hγ : (7184/80937 : ℚ) = w18delta_B_3_11_17_23_q5 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_23_q5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (571520/7238583 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_B_3_11_17_23_q5) (γnew := (571520/7238583 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (5216/59823 : ℚ) else (35080/425799 : ℚ)))
  · norm_num [w18delta_B_3_11_17_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (5216/59823 : ℚ); norm_num
    · show (0 : ℚ) < (35080/425799 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (5216/59823 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_23_q5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (35080/425799 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_23_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (571520/7238583 : ℚ) ≤ (5216/59823 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((5216/59823 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
    · show (571520/7238583 : ℚ) ≤ (35080/425799 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((35080/425799 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_23_q5_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (71680/890307 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w18delta_B_3_11_17_23_q5) (γnew := (71680/890307 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (7184/80937 : ℚ) else (35080/425799 : ℚ)))
  · norm_num [w18delta_B_3_11_17_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7184/80937 : ℚ); norm_num
    · show (0 : ℚ) < (35080/425799 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (7184/80937 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_23_q5_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (35080/425799 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (71680/890307 : ℚ) ≤ (7184/80937 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((7184/80937 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
    · show (71680/890307 : ℚ) ≤ (35080/425799 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((35080/425799 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_23_q5_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (117376/1375929 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w18delta_B_3_11_17_23_q5) (γnew := (117376/1375929 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (7184/80937 : ℚ) else (5216/59823 : ℚ)))
  · norm_num [w18delta_B_3_11_17_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7184/80937 : ℚ); norm_num
    · show (0 : ℚ) < (5216/59823 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (7184/80937 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_23_q5_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (5216/59823 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_23_q5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (117376/1375929 : ℚ) ≤ (7184/80937 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((7184/80937 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
    · show (117376/1375929 : ℚ) ≤ (5216/59823 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((5216/59823 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_23_q5_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (1166720/15135219 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w18delta_B_3_11_17_23_q5) (γnew := (1166720/15135219 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (117376/1375929 : ℚ) else if p = 17 then (71680/890307 : ℚ) else (571520/7238583 : ℚ)))
  · norm_num [w18delta_B_3_11_17_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (117376/1375929 : ℚ); norm_num
    · show (0 : ℚ) < (71680/890307 : ℚ); norm_num
    · show (0 : ℚ) < (571520/7238583 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (117376/1375929 : ℚ) ≤ w15Pi {17,23} e'
      exact w18gap_B_3_11_17_23_q5_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (71680/890307 : ℚ) ≤ w15Pi {11,23} e'
      exact w18gap_B_3_11_17_23_q5_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (571520/7238583 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_23_q5_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (1166720/15135219 : ℚ) ≤ (117376/1375929 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((117376/1375929 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
    · show (1166720/15135219 : ℚ) ≤ (71680/890307 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((71680/890307 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
    · show (1166720/15135219 : ℚ) ≤ (571520/7238583 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((571520/7238583 : ℚ) + (1 - w18delta_B_3_11_17_23_q5)); norm_num [w18delta_B_3_11_17_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_17_23_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17,23} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,17,23} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_17_23_q5 ∨ 1 - w18delta_B_3_11_17_23_q5 + (1166720/15135219 : ℚ) ≤ w15Pi (({3,11,17,23} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,17,23} : Finset ℕ).erase 3 = {11,17,23} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_17_23_q5_11_17_23 he

theorem w18win_B_3_11_17_23_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,17,23} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,17,23}) (p := 3) (Iinf := ∏ p ∈ ({3,11,17,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_17_23_q5) (γ := (1166720/15135219 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_17_23_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_17_23_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_17_23_q5_3 hv1 hv2
  · have hS : ({3,11,17,23} : Finset ℕ).erase 3 = {11,17,23} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_11_19_23_q5 : ℚ := (37/437 : ℚ)
theorem w18LBgt_B_3_11_19_23_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_19_23_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_19_23_q5_19 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_19_23_q5 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_19_23_q5_23 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_19_23_q5 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_19_23_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_B_3_11_19_23_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_B_3_11_19_23_q5]

theorem w18gap_B_3_11_19_23_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (4040/52877 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_19_23_q5_11 hv1 hv2) hv
  have hγ : (4040/52877 : ℚ) = w18delta_B_3_11_19_23_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_19_23_q5_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (680/8303 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_19_23_q5_19 hv1 hv2) hv
  have hγ : (680/8303 : ℚ) = w18delta_B_3_11_19_23_q5 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_19_23_q5_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {23} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (832/10051 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_19_23_q5_23 hv1 hv2) hv
  have hγ : (832/10051 : ℚ) = w18delta_B_3_11_19_23_q5 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_19_23_q5_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (74000/1004663 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w18delta_B_3_11_19_23_q5) (γnew := (74000/1004663 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (680/8303 : ℚ) else (4040/52877 : ℚ)))
  · norm_num [w18delta_B_3_11_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (680/8303 : ℚ); norm_num
    · show (0 : ℚ) < (4040/52877 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (680/8303 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_19_23_q5_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (4040/52877 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_19_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_19_23_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (74000/1004663 : ℚ) ≤ (680/8303 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((680/8303 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
    · show (74000/1004663 : ℚ) ≤ (4040/52877 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((4040/52877 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_19_23_q5_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (8240/110561 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w18delta_B_3_11_19_23_q5) (γnew := (8240/110561 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (832/10051 : ℚ) else (4040/52877 : ℚ)))
  · norm_num [w18delta_B_3_11_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (832/10051 : ℚ); norm_num
    · show (0 : ℚ) < (4040/52877 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (832/10051 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_19_23_q5_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (4040/52877 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_19_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (8240/110561 : ℚ) ≤ (832/10051 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((832/10051 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
    · show (8240/110561 : ℚ) ≤ (4040/52877 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((4040/52877 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_19_23_q5_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (15280/190969 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w18delta_B_3_11_19_23_q5) (γnew := (15280/190969 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 19 then (832/10051 : ℚ) else (680/8303 : ℚ)))
  · norm_num [w18delta_B_3_11_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (832/10051 : ℚ); norm_num
    · show (0 : ℚ) < (680/8303 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (832/10051 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_19_23_q5_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (680/8303 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_19_23_q5_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_11_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (15280/190969 : ℚ) ≤ (832/10051 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((832/10051 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
    · show (15280/190969 : ℚ) ≤ (680/8303 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((680/8303 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_19_23_q5_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (150800/2100659 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w18delta_B_3_11_19_23_q5) (γnew := (150800/2100659 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (15280/190969 : ℚ) else if p = 19 then (8240/110561 : ℚ) else (74000/1004663 : ℚ)))
  · norm_num [w18delta_B_3_11_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (15280/190969 : ℚ); norm_num
    · show (0 : ℚ) < (8240/110561 : ℚ); norm_num
    · show (0 : ℚ) < (74000/1004663 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (15280/190969 : ℚ) ≤ w15Pi {19,23} e'
      exact w18gap_B_3_11_19_23_q5_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (8240/110561 : ℚ) ≤ w15Pi {11,23} e'
      exact w18gap_B_3_11_19_23_q5_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (74000/1004663 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_19_23_q5_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_19_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_11_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (150800/2100659 : ℚ) ≤ (15280/190969 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((15280/190969 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
    · show (150800/2100659 : ℚ) ≤ (8240/110561 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((8240/110561 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
    · show (150800/2100659 : ℚ) ≤ (74000/1004663 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((74000/1004663 : ℚ) + (1 - w18delta_B_3_11_19_23_q5)); norm_num [w18delta_B_3_11_19_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_19_23_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,19,23} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,19,23} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_19_23_q5 ∨ 1 - w18delta_B_3_11_19_23_q5 + (150800/2100659 : ℚ) ≤ w15Pi (({3,11,19,23} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,19,23} : Finset ℕ).erase 3 = {11,19,23} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_19_23_q5_11_19_23 he

theorem w18win_B_3_11_19_23_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,19,23} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,19,23}) (p := 3) (Iinf := ∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_19_23_q5) (γ := (150800/2100659 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_19_23_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_19_23_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_19_23_q5_3 hv1 hv2
  · have hS : ({3,11,19,23} : Finset ℕ).erase 3 = {11,19,23} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_11_23_q5 : ℚ := (7/207 : ℚ)
theorem w18LBgt_B_3_11_23_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_23_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_23_q5_23 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_23_q5 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_23_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_B_3_11_23_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_B_3_11_23_q5]

theorem w18gap_B_3_11_23_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_23_q5 ∨ 1 - w18delta_B_3_11_23_q5 + (640/25047 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_23_q5_11 hv1 hv2) hv
  have hγ : (640/25047 : ℚ) = w18delta_B_3_11_23_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_23_q5_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {23} e ≤ 1 - w18delta_B_3_11_23_q5 ∨ 1 - w18delta_B_3_11_23_q5 + (152/4761 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_23_q5_23 hv1 hv2) hv
  have hγ : (152/4761 : ℚ) = w18delta_B_3_11_23_q5 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_23_q5_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w18delta_B_3_11_23_q5 ∨ 1 - w18delta_B_3_11_23_q5 + (1240/52371 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w18delta_B_3_11_23_q5) (γnew := (1240/52371 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (152/4761 : ℚ) else (640/25047 : ℚ)))
  · norm_num [w18delta_B_3_11_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (152/4761 : ℚ); norm_num
    · show (0 : ℚ) < (640/25047 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_23_q5 ∨ 1 - w18delta_B_3_11_23_q5 + (152/4761 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_23_q5_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_23_q5 ∨ 1 - w18delta_B_3_11_23_q5 + (640/25047 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_23_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_23_q5_11 hv1 hv2
    · exact w18LBgt_B_3_11_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1240/52371 : ℚ) ≤ (152/4761 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((152/4761 : ℚ) + (1 - w18delta_B_3_11_23_q5)); norm_num [w18delta_B_3_11_23_q5]
    · show (1240/52371 : ℚ) ≤ (640/25047 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((640/25047 : ℚ) + (1 - w18delta_B_3_11_23_q5)); norm_num [w18delta_B_3_11_23_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_23_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,23} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,23} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_23_q5 ∨ 1 - w18delta_B_3_11_23_q5 + (1240/52371 : ℚ) ≤ w15Pi (({3,11,23} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,23} : Finset ℕ).erase 3 = {11,23} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_23_q5_11_23 he

theorem w18win_B_3_11_23_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,23} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,23}) (p := 3) (Iinf := ∏ p ∈ ({3,11,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_23_q5) (γ := (1240/52371 : ℚ)) (LBp := 3) (capp := 2) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_23_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_23_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_23_q5_3 hv1 hv2
  · have hS : ({3,11,23} : Finset ℕ).erase 3 = {11,23} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_17_19_23_q5 : ℚ := (389/7429 : ℚ)
theorem w18LBgt_B_3_17_19_23_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_17_19_23_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_17_19_23_q5_19 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_17_19_23_q5 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_17_19_23_q5_23 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_17_19_23_q5 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_17_19_23_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_B_3_17_19_23_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_B_3_17_19_23_q5]

theorem w18gap_B_3_17_19_23_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (6176/126293 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_B_3_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_17_19_23_q5_17 hv1 hv2) hv
  have hγ : (6176/126293 : ℚ) = w18delta_B_3_17_19_23_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_17_19_23_q5_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (7000/141151 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w18delta_B_3_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_17_19_23_q5_19 hv1 hv2) hv
  have hγ : (7000/141151 : ℚ) = w18delta_B_3_17_19_23_q5 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_17_19_23_q5_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {23} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (8624/170867 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w18delta_B_3_17_19_23_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_17_19_23_q5_23 hv1 hv2) hv
  have hγ : (8624/170867 : ℚ) = w18delta_B_3_17_19_23_q5 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_17_19_23_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_17_19_23_q5_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (110720/2399567 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w18delta_B_3_17_19_23_q5) (γnew := (110720/2399567 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (7000/141151 : ℚ) else (6176/126293 : ℚ)))
  · norm_num [w18delta_B_3_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7000/141151 : ℚ); norm_num
    · show (0 : ℚ) < (6176/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (7000/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_17_19_23_q5_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (6176/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_17_19_23_q5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_17_19_23_q5_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (110720/2399567 : ℚ) ≤ (7000/141151 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((7000/141151 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
    · show (110720/2399567 : ℚ) ≤ (6176/126293 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((6176/126293 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_17_19_23_q5_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (136576/2904739 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w18delta_B_3_17_19_23_q5) (γnew := (136576/2904739 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (8624/170867 : ℚ) else (6176/126293 : ℚ)))
  · norm_num [w18delta_B_3_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8624/170867 : ℚ); norm_num
    · show (0 : ℚ) < (6176/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (8624/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_17_19_23_q5_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (6176/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_17_19_23_q5_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (136576/2904739 : ℚ) ≤ (8624/170867 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((8624/170867 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
    · show (136576/2904739 : ℚ) ≤ (6176/126293 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((6176/126293 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_17_19_23_q5_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (154880/3246473 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w18delta_B_3_17_19_23_q5) (γnew := (154880/3246473 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 19 then (8624/170867 : ℚ) else (7000/141151 : ℚ)))
  · norm_num [w18delta_B_3_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (8624/170867 : ℚ); norm_num
    · show (0 : ℚ) < (7000/141151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (8624/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_17_19_23_q5_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (7000/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_17_19_23_q5_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_17_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (154880/3246473 : ℚ) ≤ (8624/170867 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((8624/170867 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
    · show (154880/3246473 : ℚ) ≤ (7000/141151 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((7000/141151 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_17_19_23_q5_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (2442880/55190041 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w18delta_B_3_17_19_23_q5) (γnew := (2442880/55190041 : ℚ)) (LB := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (154880/3246473 : ℚ) else if p = 19 then (136576/2904739 : ℚ) else (110720/2399567 : ℚ)))
  · norm_num [w18delta_B_3_17_19_23_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (154880/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (136576/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (110720/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (154880/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w18gap_B_3_17_19_23_q5_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (136576/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w18gap_B_3_17_19_23_q5_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (110720/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_17_19_23_q5_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_17_19_23_q5_17 hv1 hv2
    · exact w18LBgt_B_3_17_19_23_q5_19 hv1 hv2
    · exact w18LBgt_B_3_17_19_23_q5_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2442880/55190041 : ℚ) ≤ (154880/3246473 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((154880/3246473 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
    · show (2442880/55190041 : ℚ) ≤ (136576/2904739 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((136576/2904739 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
    · show (2442880/55190041 : ℚ) ≤ (110720/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((110720/2399567 : ℚ) + (1 - w18delta_B_3_17_19_23_q5)); norm_num [w18delta_B_3_17_19_23_q5]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_17_19_23_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,17,19,23} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,17,19,23} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_17_19_23_q5 ∨ 1 - w18delta_B_3_17_19_23_q5 + (2442880/55190041 : ℚ) ≤ w15Pi (({3,17,19,23} : Finset ℕ).erase 3) e := by
  have hS : ({3,17,19,23} : Finset ℕ).erase 3 = {17,19,23} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_17_19_23_q5_17_19_23 he

theorem w18win_B_3_17_19_23_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,17,19,23} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,17,19,23}) (p := 3) (Iinf := ∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_17_19_23_q5) (γ := (2442880/55190041 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_17_19_23_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_17_19_23_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_17_19_23_q5_3 hv1 hv2
  · have hS : ({3,17,19,23} : Finset ℕ).erase 3 = {17,19,23} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_11_17_19_q7 : ℚ := (193/3553 : ℚ)
theorem w18LBgt_B_3_11_17_19_q7_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_q7 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_q7_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_q7 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_q7_19 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_q7 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_17_19_q7_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_B_3_11_17_19_q7 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_B_3_11_17_19_q7]

theorem w18gap_B_3_11_17_19_q7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (1800/39083 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_q7_11 hv1 hv2) hv
  have hγ : (1800/39083 : ℚ) = w18delta_B_3_11_17_19_q7 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_q7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (3072/60401 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_q7_17 hv1 hv2) hv
  have hγ : (3072/60401 : ℚ) = w18delta_B_3_11_17_19_q7 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_q7_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (3480/67507 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_q7_19 hv1 hv2) hv
  have hγ : (3480/67507 : ℚ) = w18delta_B_3_11_17_19_q7 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_q7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (28320/664411 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_B_3_11_17_19_q7) (γnew := (28320/664411 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (3072/60401 : ℚ) else (1800/39083 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3072/60401 : ℚ); norm_num
    · show (0 : ℚ) < (1800/39083 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (3072/60401 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_q7_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (1800/39083 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_q7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q7_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (28320/664411 : ℚ) ≤ (3072/60401 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((3072/60401 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
    · show (28320/664411 : ℚ) ≤ (1800/39083 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1800/39083 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_q7_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (32160/742577 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w18delta_B_3_11_17_19_q7) (γnew := (32160/742577 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (3480/67507 : ℚ) else (1800/39083 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3480/67507 : ℚ); norm_num
    · show (0 : ℚ) < (1800/39083 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (3480/67507 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_q7_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (1800/39083 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_q7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (32160/742577 : ℚ) ≤ (3480/67507 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((3480/67507 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
    · show (32160/742577 : ℚ) ≤ (1800/39083 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1800/39083 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_q7_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (55200/1147619 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w18delta_B_3_11_17_19_q7) (γnew := (55200/1147619 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (3480/67507 : ℚ) else (3072/60401 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3480/67507 : ℚ); norm_num
    · show (0 : ℚ) < (3072/60401 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (3480/67507 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_q7_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (3072/60401 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_q7_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (55200/1147619 : ℚ) ≤ (3480/67507 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3480/67507 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
    · show (55200/1147619 : ℚ) ≤ (3072/60401 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((3072/60401 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_q7_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (503520/12623809 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w18delta_B_3_11_17_19_q7) (γnew := (503520/12623809 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (55200/1147619 : ℚ) else if p = 17 then (32160/742577 : ℚ) else (28320/664411 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (55200/1147619 : ℚ); norm_num
    · show (0 : ℚ) < (32160/742577 : ℚ); norm_num
    · show (0 : ℚ) < (28320/664411 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (55200/1147619 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_11_17_19_q7_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (32160/742577 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_17_19_q7_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (28320/664411 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_19_q7_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_q7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (503520/12623809 : ℚ) ≤ (55200/1147619 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((55200/1147619 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
    · show (503520/12623809 : ℚ) ≤ (32160/742577 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((32160/742577 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
    · show (503520/12623809 : ℚ) ≤ (28320/664411 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((28320/664411 : ℚ) + (1 - w18delta_B_3_11_17_19_q7)); norm_num [w18delta_B_3_11_17_19_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_17_19_q7_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17,19} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,17,19} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_17_19_q7 ∨ 1 - w18delta_B_3_11_17_19_q7 + (503520/12623809 : ℚ) ≤ w15Pi (({3,11,17,19} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_17_19_q7_11_17_19 he

theorem w18win_B_3_11_17_19_q7 {M' : ℕ} (hq : Nat.Prime 7) (hqM' : ¬7 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,17,19} : Finset ℕ))
    (hE0 : 0 ≤ ((7 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (7 : ℚ) * (M' : ℚ))
    (hE52 : ((7 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (7 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,17,19}) (p := 3) (Iinf := ∏ p ∈ ({3,11,17,19} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_17_19_q7) (γ := (503520/12623809 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_17_19_q7]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_17_19_q7_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_17_19_q7_3 hv1 hv2
  · have hS : ({3,11,17,19} : Finset ℕ).erase 3 = {11,17,19} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_B_3_11_17_19_23_q7 : ℚ := (709/7429 : ℚ)
theorem w18LBgt_B_3_11_17_19_23_q7_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q7 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_23_q7_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q7 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_23_q7_19 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q7 ≤ 1 / (19 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_B_3_11_17_19_23_q7_23 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_B_3_11_17_19_23_q7 ≤ 1 / (23 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_B_3_11_17_19_23_q7_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_B_3_11_17_19_23_q7 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_B_3_11_17_19_23_q7]

theorem w18gap_B_3_11_17_19_23_q7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (78360/898909 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2) hv
  have hγ : (78360/898909 : ℚ) = w18delta_B_3_11_17_19_23_q7 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (11616/126293 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2) hv
  have hγ : (11616/126293 : ℚ) = w18delta_B_3_11_17_19_23_q7 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q7_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (13080/141151 : ℚ) ≤ w15Pi {19} e := by
  have hv := he 19 (by decide)
  have h := w15_gap_singleton (p := 19) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2) hv
  have hγ : (13080/141151 : ℚ) = w18delta_B_3_11_17_19_23_q7 - 1 / (19 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q7_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (15984/170867 : ℚ) ≤ w15Pi {23} e := by
  have hv := he 23 (by decide)
  have h := w15_gap_singleton (p := 23) (vmin := 1) (LB := 1) (δ := w18delta_B_3_11_17_19_23_q7) (by norm_num) (fun v hv1 hv2 => w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2) hv
  have hγ : (15984/170867 : ℚ) = w18delta_B_3_11_17_19_23_q7 - 1 / (23 : ℚ) ^ (1 + 1) := by norm_num [w18delta_B_3_11_17_19_23_q7]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_B_3_11_17_19_23_q7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (1279680/15281453 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (11616/126293 : ℚ) else (78360/898909 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_23_q7_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_23_q7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1279680/15281453 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((11616/126293 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (1279680/15281453 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((78360/898909 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_11_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e := by
  apply w15_gap_step (S := {11,19}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (1441920/17079271 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (13080/141151 : ℚ) else (78360/898909 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,19} : Finset ℕ).erase 11 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_23_q7_19 he'
    · have hS : ({11,19} : Finset ℕ).erase 19 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_23_q7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1441920/17079271 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((13080/141151 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (1441920/17079271 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((78360/898909 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_11_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e := by
  apply w15_gap_step (S := {11,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (160320/1879537 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (15984/170867 : ℚ) else (78360/898909 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (78360/898909 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,23} : Finset ℕ).erase 11 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_19_23_q7_23 he'
    · have hS : ({11,23} : Finset ℕ).erase 23 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (78360/898909 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_B_3_11_17_19_23_q7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (160320/1879537 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((15984/170867 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (160320/1879537 : ℚ) ≤ (78360/898909 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((78360/898909 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e := by
  apply w15_gap_step (S := {17,19}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (214080/2399567 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (13080/141151 : ℚ) else (11616/126293 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,19} : Finset ℕ).erase 17 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_23_q7_19 he'
    · have hS : ({17,19} : Finset ℕ).erase 19 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_23_q7_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (214080/2399567 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((13080/141151 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (214080/2399567 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((11616/126293 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e := by
  apply w15_gap_step (S := {17,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (261696/2904739 : ℚ)) (LB := (fun p => if p = 17 then 1 else 1)) (B := (fun p => if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (15984/170867 : ℚ) else (11616/126293 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (11616/126293 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({17,23} : Finset ℕ).erase 17 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_19_23_q7_23 he'
    · have hS : ({17,23} : Finset ℕ).erase 23 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (11616/126293 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_B_3_11_17_19_23_q7_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (261696/2904739 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((15984/170867 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (261696/2904739 : ℚ) ≤ (11616/126293 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((11616/126293 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e := by
  apply w15_gap_step (S := {19,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (294720/3246473 : ℚ)) (LB := (fun p => if p = 19 then 1 else 1)) (B := (fun p => if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 19 then (15984/170867 : ℚ) else (13080/141151 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (15984/170867 : ℚ); norm_num
    · show (0 : ℚ) < (13080/141151 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({19,23} : Finset ℕ).erase 19 = {23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (15984/170867 : ℚ) ≤ w15Pi {23} e'
      exact w18gap_B_3_11_17_19_23_q7_23 he'
    · have hS : ({19,23} : Finset ℕ).erase 23 = {19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (13080/141151 : ℚ) ≤ w15Pi {19} e'
      exact w18gap_B_3_11_17_19_23_q7_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (294720/3246473 : ℚ) ≤ (15984/170867 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((15984/170867 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (294720/3246473 : ℚ) ≤ (13080/141151 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((13080/141151 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_11_17_19 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,19} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (23519040/290347607 : ℚ) ≤ w15Pi {11,17,19} e := by
  apply w15_gap_step (S := {11,17,19}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (23519040/290347607 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (214080/2399567 : ℚ) else if p = 17 then (1441920/17079271 : ℚ) else (1279680/15281453 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (214080/2399567 : ℚ); norm_num
    · show (0 : ℚ) < (1441920/17079271 : ℚ); norm_num
    · show (0 : ℚ) < (1279680/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,19} : Finset ℕ).erase 11 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_11_17_19_23_q7_17_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 17 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_17_19_23_q7_11_19 he'
    · have hS : ({11,17,19} : Finset ℕ).erase 19 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_19_23_q7_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (23519040/290347607 : ℚ) ≤ (214080/2399567 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((214080/2399567 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (23519040/290347607 : ℚ) ≤ (1441920/17079271 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1441920/17079271 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (23519040/290347607 : ℚ) ≤ (1279680/15281453 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((1279680/15281453 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_11_17_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (2616000/31952129 : ℚ) ≤ w15Pi {11,17,23} e := by
  apply w15_gap_step (S := {11,17,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (2616000/31952129 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (261696/2904739 : ℚ) else if p = 17 then (160320/1879537 : ℚ) else (1279680/15281453 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (261696/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (160320/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (1279680/15281453 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,17,23} : Finset ℕ).erase 11 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w18gap_B_3_11_17_19_23_q7_17_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 17 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w18gap_B_3_11_17_19_23_q7_11_23 he'
    · have hS : ({11,17,23} : Finset ℕ).erase 23 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (1279680/15281453 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_B_3_11_17_19_23_q7_11_17 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2616000/31952129 : ℚ) ≤ (261696/2904739 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((261696/2904739 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (2616000/31952129 : ℚ) ≤ (160320/1879537 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((160320/1879537 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (2616000/31952129 : ℚ) ≤ (1279680/15281453 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1279680/15281453 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_11_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (2948160/35711203 : ℚ) ≤ w15Pi {11,19,23} e := by
  apply w15_gap_step (S := {11,19,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (2948160/35711203 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (294720/3246473 : ℚ) else if p = 19 then (160320/1879537 : ℚ) else (1441920/17079271 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (294720/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (160320/1879537 : ℚ); norm_num
    · show (0 : ℚ) < (1441920/17079271 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,19,23} : Finset ℕ).erase 11 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w18gap_B_3_11_17_19_23_q7_19_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 19 = {11,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (160320/1879537 : ℚ) ≤ w15Pi {11,23} e'
      exact w18gap_B_3_11_17_19_23_q7_11_23 he'
    · have hS : ({11,19,23} : Finset ℕ).erase 23 = {11,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (1441920/17079271 : ℚ) ≤ w15Pi {11,19} e'
      exact w18gap_B_3_11_17_19_23_q7_11_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (2948160/35711203 : ℚ) ≤ (294720/3246473 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((294720/3246473 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (2948160/35711203 : ℚ) ≤ (160320/1879537 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((160320/1879537 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (2948160/35711203 : ℚ) ≤ (1441920/17079271 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((1441920/17079271 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({17,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17,19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (4820160/55190041 : ℚ) ≤ w15Pi {17,19,23} e := by
  apply w15_gap_step (S := {17,19,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (4820160/55190041 : ℚ)) (LB := (fun p => if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 17 then (294720/3246473 : ℚ) else if p = 19 then (261696/2904739 : ℚ) else (214080/2399567 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (294720/3246473 : ℚ); norm_num
    · show (0 : ℚ) < (261696/2904739 : ℚ); norm_num
    · show (0 : ℚ) < (214080/2399567 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({17,19,23} : Finset ℕ).erase 17 = {19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (294720/3246473 : ℚ) ≤ w15Pi {19,23} e'
      exact w18gap_B_3_11_17_19_23_q7_19_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 19 = {17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (261696/2904739 : ℚ) ≤ w15Pi {17,23} e'
      exact w18gap_B_3_11_17_19_23_q7_17_23 he'
    · have hS : ({17,19,23} : Finset ℕ).erase 23 = {17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (214080/2399567 : ℚ) ≤ w15Pi {17,19} e'
      exact w18gap_B_3_11_17_19_23_q7_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4820160/55190041 : ℚ) ≤ (294720/3246473 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((294720/3246473 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (4820160/55190041 : ℚ) ≤ (261696/2904739 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((261696/2904739 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (4820160/55190041 : ℚ) ≤ (214080/2399567 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((214080/2399567 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18gap_B_3_11_17_19_23_q7_11_17_19_23 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17,19,23} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17,19,23} e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (48045120/607090451 : ℚ) ≤ w15Pi {11,17,19,23} e := by
  apply w15_gap_step (S := {11,17,19,23}) (δ := w18delta_B_3_11_17_19_23_q7) (γnew := (48045120/607090451 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 17 then 0 else if p = 19 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (4820160/55190041 : ℚ) else if p = 17 then (2948160/35711203 : ℚ) else if p = 19 then (2616000/31952129 : ℚ) else (23519040/290347607 : ℚ)))
  · norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (4820160/55190041 : ℚ); norm_num
    · show (0 : ℚ) < (2948160/35711203 : ℚ); norm_num
    · show (0 : ℚ) < (2616000/31952129 : ℚ); norm_num
    · show (0 : ℚ) < (23519040/290347607 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({11,17,19,23} : Finset ℕ).erase 11 = {17,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17,19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (4820160/55190041 : ℚ) ≤ w15Pi {17,19,23} e'
      exact w18gap_B_3_11_17_19_23_q7_17_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 17 = {11,19,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,19,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (2948160/35711203 : ℚ) ≤ w15Pi {11,19,23} e'
      exact w18gap_B_3_11_17_19_23_q7_11_19_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 19 = {11,17,23} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,23} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (2616000/31952129 : ℚ) ≤ w15Pi {11,17,23} e'
      exact w18gap_B_3_11_17_19_23_q7_11_17_23 he'
    · have hS : ({11,17,19,23} : Finset ℕ).erase 23 = {11,17,19} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17,19} e' ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (23519040/290347607 : ℚ) ≤ w15Pi {11,17,19} e'
      exact w18gap_B_3_11_17_19_23_q7_11_17_19 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBgt_B_3_11_17_19_23_q7_11 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_17 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_19 hv1 hv2
    · exact w18LBgt_B_3_11_17_19_23_q7_23 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (48045120/607090451 : ℚ) ≤ (4820160/55190041 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4820160/55190041 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (48045120/607090451 : ℚ) ≤ (2948160/35711203 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2948160/35711203 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (48045120/607090451 : ℚ) ≤ (2616000/31952129 : ℚ) - (1 / (19 : ℚ) ^ (0 + 2)) * ((2616000/31952129 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
    · show (48045120/607090451 : ℚ) ≤ (23519040/290347607 : ℚ) - (1 / (23 : ℚ) ^ (0 + 2)) * ((23519040/290347607 : ℚ) + (1 - w18delta_B_3_11_17_19_23_q7)); norm_num [w18delta_B_3_11_17_19_23_q7]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    have h19L : (1 : ℕ) ≤ e' 19 := (he' 19 (by decide)).1
    have h19R : e' 19 ≤ (0 : ℕ) := (he' 19 (by decide)).2
    have h23L : (1 : ℕ) ≤ e' 23 := (he' 23 (by decide)).1
    have h23R : e' 23 ≤ (0 : ℕ) := (he' 23 (by decide)).2
    omega
  · exact he

theorem w18capgap_B_3_11_17_19_23_q7_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17,19,23} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,17,19,23} : Finset ℕ).erase 3) e ≤ 1 - w18delta_B_3_11_17_19_23_q7 ∨ 1 - w18delta_B_3_11_17_19_23_q7 + (48045120/607090451 : ℚ) ≤ w15Pi (({3,11,17,19,23} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,17,19,23} : Finset ℕ).erase 3 = {11,17,19,23} := by decide
  rw [hS] at he ⊢
  exact w18gap_B_3_11_17_19_23_q7_11_17_19_23 he

theorem w18win_B_3_11_17_19_23_q7 {M' : ℕ} (hq : Nat.Prime 7) (hqM' : ¬7 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,17,19,23} : Finset ℕ))
    (hE0 : 0 ≤ ((7 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (7 : ℚ) * (M' : ℚ))
    (hE52 : ((7 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (7 : ℚ) * (M' : ℚ) ≤ 52) : False := by
  refine w18_capLB_false (Sall := {3,11,17,19,23}) (p := 3) (Iinf := ∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_B_3_11_17_19_23_q7) (γ := (48045120/607090451 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_B_3_11_17_19_23_q7]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_B_3_11_17_19_23_q7_3 he
  · intro v hv1 hv2
    exact w18LBle_B_3_11_17_19_23_q7_3 hv1 hv2
  · have hS : ({3,11,17,19,23} : Finset ℕ).erase 3 = {11,17,19,23} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

set_option maxHeartbeats 6400000 in
theorem w18_windowQ_betaB_5_7 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,11,17} : Finset ℕ), 5), (({3,11,19} : Finset ℕ), 5), (({3,17,19} : Finset ℕ), 5), (({3,11,17} : Finset ℕ), 7), (({3,11,17,23} : Finset ℕ), 7), (({3,11,19,23} : Finset ℕ), 7), (({3,17,19,23} : Finset ℕ), 7), (({3,11,17,19,23} : Finset ℕ), 13), (({3,11,17,19,23} : Finset ℕ), 29)]) → (75 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    q ∈ ([5,7] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
    2 * D ≤ sigma D → sigma D ≤ 2 * D + 50 → q ∣ D → (75 : ℤ) ≤ slack (M * q) D := by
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
  have hE52 : ((q : ℚ) + 1) * (sigma D' : ℚ) - 2 * (q : ℚ) * (D' : ℚ) ≤ 50 := by
    have h1 : (sigma D : ℚ) ≤ ((2 * D + 50 : ℕ) : ℚ) := by exact_mod_cast hle
    rw [hσD, hDeq] at h1
    push_cast at h1
    linarith [h1]
  have hbig : 100000000 < q * D' := by rw [← hDeq]; exact hgt
  have hsuppSub : ∀ p ∈ D'.primeFactors, p ∈ ({3,11,17,19,23} : Finset ℕ) := by
    intro p hp
    have h2 := Nat.primeFactors_mono hD'M hMne hp
    rwa [w12_primeFactors_betaB hMne hModd hpmax hβ] at h2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqmem
  rcases hqmem with rfl|rfl
  · -- q = 5
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (5 : ℚ) / ((5 : ℚ) + 1)
    · exact False.elim (w18_window_false_of_thr hq hD'0 hthr hE0)
    · by_cases h3 : 3 ∣ D' <;> by_cases h11 : 11 ∣ D' <;> by_cases h17 : 17 ∣ D' <;> by_cases h19 : 19 ∣ D' <;> by_cases h23 : 23 ∣ D'
      · have hsupp : D'.primeFactors = ({3,11,17,19,23} : Finset ℕ) := by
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
        exact False.elim (w18win_B_3_11_17_19_23_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11,17,19} : Finset ℕ) := by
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
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_B_3_11_17_19_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_B_3_11_17_23_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 5 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_B_3_11_19_23_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 5 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_B_3_11_23_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_B_3_17_19_23_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 5 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,19,23} : Finset ℕ) := by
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
      · have hsupp : D'.primeFactors = ({11,17,19} : Finset ℕ) := by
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
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · intro h
            exact (Finset.notMem_empty p h).elim
        rw [hsupp] at hthr
        simp only [Finset.prod_empty] at hthr
        norm_num at hthr
  · -- q = 7
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (7 : ℚ) / ((7 : ℚ) + 1)
    · exact False.elim (w18_window_false_of_thr hq hD'0 hthr hE0)
    · by_cases h3 : 3 ∣ D' <;> by_cases h11 : 11 ∣ D' <;> by_cases h17 : 17 ∣ D' <;> by_cases h19 : 19 ∣ D' <;> by_cases h23 : 23 ∣ D'
      · have hsupp : D'.primeFactors = ({3,11,17,19,23} : Finset ℕ) := by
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
        exact False.elim (w18win_B_3_11_17_19_23_q7 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11,17,19} : Finset ℕ) := by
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
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact False.elim (w18win_B_3_11_17_19_q7 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by push_cast at hE52; linarith [hE52]))
      · have hsupp : D'.primeFactors = ({3,11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 7 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 7 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 7 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        exact hgr M 7 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
      · have hsupp : D'.primeFactors = ({3,17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({3,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · simp
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,19,23} : Finset ℕ) := by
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
      · have hsupp : D'.primeFactors = ({11,17,19} : Finset ℕ) := by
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
            · exact absurd hpdvd h23
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({11,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · simp
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · simp
          · rintro (rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · simp
            · exact absurd hpdvd h23
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({17} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · simp
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19,23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · simp
          · rintro (rfl|rfl) <;> refine ⟨by norm_num, ?_, hD'0⟩ <;> assumption
        rw [hsupp] at hthr
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({19} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · simp
            · exact absurd hpdvd h23
          · rintro rfl
            refine ⟨by norm_num, ?_, hD'0⟩
            assumption
        rw [hsupp] at hthr
        rw [Finset.prod_singleton] at hthr
        norm_num at hthr
      · have hsupp : D'.primeFactors = ({23} : Finset ℕ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hpdvd, -⟩
            have hpm := hsuppSub p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hD'0⟩)
            fin_cases hpm
            · exact absurd hpdvd h3
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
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
            · exact absurd hpdvd h11
            · exact absurd hpdvd h17
            · exact absurd hpdvd h19
            · exact absurd hpdvd h23
          · intro h
            exact (Finset.notMem_empty p h).elim
        rw [hsupp] at hthr
        simp only [Finset.prod_empty] at hthr
        norm_num at hthr

end Erdos470