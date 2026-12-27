import Erdos470.StepCost53e
import Erdos470.StepCost53d
import Erdos470.FitExcAlt
import Erdos470.Lifting
import Mathlib.Tactic

/-!
# Wave-18 (H2 Phase 6): cap<LB window combos (chunk betaA_q5)

Per-combo γ⁺ subset lemmas (wave15 pattern, integrated `w15_gap_step/singleton`),
LBgt/LBle lemmas, capgap, and combo theorems via integrated `w18_capLB_false`.
Window clause: thr≥1 by generic `w18_window_false_of_thr` / norm_num leaves;
grid combos deferred to the named residual `w19GridResidualA` (exact list).
-/

namespace Erdos470

open Finset

set_option maxRecDepth 8192

/-- Remaining grid combos (exact list from corrected Python classification). -/
abbrev w19GridResidualA : Prop :=
  ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
      2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D →
      (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) →
      (77 : ℤ) ≤ slack (M * q) D


def w18delta_A1_7_q5 : ℚ := (1/21 : ℚ)
theorem w18LBgt_A1_7_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_q5 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_q5]

theorem w18LBgt_A1_7_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_q5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_q5]

theorem w18LBle_A1_7_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_q5 < 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_q5_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_7_q5 ∨ 1 - w18delta_A1_7_q5 + (2/189 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_7_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_q5_3 hv1 hv2) hv
  have hγ : (2/189 : ℚ) = w18delta_A1_7_q5 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_7_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_q5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_q5 ∨ 1 - w18delta_A1_7_q5 + (4/147 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_q5_7 hv1 hv2) hv
  have hγ : (4/147 : ℚ) = w18delta_A1_7_q5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18capgap_A1_7_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_q5 ∨ 1 - w18delta_A1_7_q5 + (4/147 : ℚ) ≤ w15Pi (({3,7} : Finset ℕ).erase 3) e := by
  have hS : ({3,7} : Finset ℕ).erase 3 = {7} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_q5_7 he

theorem w18capgap_A1_7_q5_7 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7} : Finset ℕ).erase 7, 1 ≤ e i) :
    w15Pi (({3,7} : Finset ℕ).erase 7) e ≤ 1 - w18delta_A1_7_q5 ∨ 1 - w18delta_A1_7_q5 + (2/189 : ℚ) ≤ w15Pi (({3,7} : Finset ℕ).erase 7) e := by
  have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_q5_3 he

theorem w18win_A1_7_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 5 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,7}) (Iinf := ∏ p ∈ ({3,7} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_q5) (γf := (fun p => if p = 3 then (4/147 : ℚ) else (2/189 : ℚ))) (LBf := (fun p => if p = 3 then 2 else 1)) (capf := (fun p => if p = 3 then 1 else 2)) (MOf := fun e => ∏ p ∈ {3,7}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,7}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4/147 : ℚ); norm_num
    · show (0 : ℚ) < (2/189 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18capgap_A1_7_q5_3 he
    · exact w18capgap_A1_7_q5_7 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBle_A1_7_q5_3 hv1 hv2
    · exact w18LBle_A1_7_q5_7 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,7} : Finset ℕ).erase 7 = {3} := by decide
      rw [hS, Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,7}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,7}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_7_11_13_q5 : ℚ := (201/1001 : ℚ)
theorem w18LBgt_A1_7_11_13_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_q5_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q5 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_q5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (1264/7007 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q5_7 hv1 hv2) hv
  have hγ : (1264/7007 : ℚ) = w18delta_A1_7_11_13_q5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2120/11011 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q5_11 hv1 hv2) hv
  have hγ : (2120/11011 : ℚ) = w18delta_A1_7_11_13_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q5_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2536/13013 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_q5_13 hv1 hv2) hv
  have hγ : (2536/13013 : ℚ) = w18delta_A1_7_11_13_q5 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_q5_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (13280/77077 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_q5) (γnew := (13280/77077 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2120/11011 : ℚ) else (1264/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2120/11011 : ℚ); norm_num
    · show (0 : ℚ) < (1264/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2120/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q5_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (1264/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q5_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (13280/77077 : ℚ) ≤ (2120/11011 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((2120/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
    · show (13280/77077 : ℚ) ≤ (1264/7007 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1264/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q5_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2272/13013 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_q5) (γnew := (2272/13013 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (2536/13013 : ℚ) else (1264/7007 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2536/13013 : ℚ); norm_num
    · show (0 : ℚ) < (1264/7007 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2536/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q5_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (1264/7007 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2272/13013 : ℚ) ≤ (2536/13013 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((2536/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
    · show (2272/13013 : ℚ) ≤ (1264/7007 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1264/7007 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q5_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (26720/143143 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_q5) (γnew := (26720/143143 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (2536/13013 : ℚ) else (2120/11011 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (2536/13013 : ℚ); norm_num
    · show (0 : ℚ) < (2120/11011 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2536/13013 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_q5_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2120/11011 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (26720/143143 : ℚ) ≤ (2536/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((2536/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
    · show (26720/143143 : ℚ) ≤ (2120/11011 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((2120/11011 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_q5_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (23840/143143 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_q5) (γnew := (23840/143143 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (26720/143143 : ℚ) else if p = 11 then (2272/13013 : ℚ) else (13280/77077 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (26720/143143 : ℚ); norm_num
    · show (0 : ℚ) < (2272/13013 : ℚ); norm_num
    · show (0 : ℚ) < (13280/77077 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (26720/143143 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_q5_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (2272/13013 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_q5_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (13280/77077 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_q5_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (23840/143143 : ℚ) ≤ (26720/143143 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((26720/143143 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
    · show (23840/143143 : ℚ) ≤ (2272/13013 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((2272/13013 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
    · show (23840/143143 : ℚ) ≤ (13280/77077 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((13280/77077 : ℚ) + (1 - w18delta_A1_7_11_13_q5)); norm_num [w18delta_A1_7_11_13_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_q5 ∨ 1 - w18delta_A1_7_11_13_q5 + (23840/143143 : ℚ) ≤ w15Pi (({3,7,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_q5_7_11_13 he

theorem w18win_A1_7_11_13_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,13}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_q5) (γ := (23840/143143 : ℚ)) (LBp := 1) (capp := 0) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_13_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_13_q5_3 hv1 hv2
  · have hS : ({3,7,11,13} : Finset ℕ).erase 3 = {7,11,13} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_11_13_17_q5 : ℚ := (4217/17017 : ℚ)
theorem w18LBgt_A1_7_11_13_17_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_17_q5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_17_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_17_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_17_q5_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_17_q5 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_13_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_17_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_13_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_13_17_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_13_17_q5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (27088/119119 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2) hv
  have hγ : (27088/119119 : ℚ) = w18delta_A1_7_11_13_17_q5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_17_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (44840/187187 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2) hv
  have hγ : (44840/187187 : ℚ) = w18delta_A1_7_11_13_17_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_17_q5_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (53512/221221 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2) hv
  have hγ : (53512/221221 : ℚ) = w18delta_A1_7_11_13_17_q5 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_17_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (70688/289289 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2) hv
  have hγ : (70688/289289 : ℚ) = w18delta_A1_7_11_13_17_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_13_17_q5_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (287360/1310309 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (287360/1310309 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (44840/187187 : ℚ) else (27088/119119 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (44840/187187 : ℚ); norm_num
    · show (0 : ℚ) < (27088/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (44840/187187 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_17_q5_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (27088/119119 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (287360/1310309 : ℚ) ≤ (44840/187187 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((44840/187187 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (287360/1310309 : ℚ) ≤ (27088/119119 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((27088/119119 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (49024/221221 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (49024/221221 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (53512/221221 : ℚ) else (27088/119119 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (53512/221221 : ℚ); norm_num
    · show (0 : ℚ) < (27088/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (53512/221221 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_17_q5_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (27088/119119 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (49024/221221 : ℚ) ≤ (53512/221221 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((53512/221221 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (49024/221221 : ℚ) ≤ (27088/119119 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((27088/119119 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (453632/2025023 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (453632/2025023 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (70688/289289 : ℚ) else (27088/119119 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (70688/289289 : ℚ); norm_num
    · show (0 : ℚ) < (27088/119119 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (70688/289289 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_13_17_q5_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (27088/119119 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_13_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (453632/2025023 : ℚ) ≤ (70688/289289 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((70688/289289 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (453632/2025023 : ℚ) ≤ (27088/119119 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((27088/119119 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (568640/2433431 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (568640/2433431 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (53512/221221 : ℚ) else (44840/187187 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (53512/221221 : ℚ); norm_num
    · show (0 : ℚ) < (44840/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (53512/221221 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_17_q5_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (44840/187187 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_17_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (568640/2433431 : ℚ) ≤ (53512/221221 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((53512/221221 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (568640/2433431 : ℚ) ≤ (44840/187187 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((44840/187187 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (751360/3182179 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (751360/3182179 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (70688/289289 : ℚ) else (44840/187187 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (70688/289289 : ℚ); norm_num
    · show (0 : ℚ) < (44840/187187 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (70688/289289 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_13_17_q5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (44840/187187 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_13_17_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (751360/3182179 : ℚ) ≤ (70688/289289 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((70688/289289 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (751360/3182179 : ℚ) ≤ (44840/187187 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((44840/187187 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (896768/3760757 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (896768/3760757 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (70688/289289 : ℚ) else (53512/221221 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (70688/289289 : ℚ); norm_num
    · show (0 : ℚ) < (53512/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (70688/289289 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_13_17_q5_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (53512/221221 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_11_13_17_q5_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (896768/3760757 : ℚ) ≤ (70688/289289 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((70688/289289 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (896768/3760757 : ℚ) ≤ (53512/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((53512/221221 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_7_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (74240/347633 : ℚ) ≤ w15Pi {7,11,13} e := by
  apply w15_gap_step (S := {7,11,13}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (74240/347633 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (568640/2433431 : ℚ) else if p = 11 then (49024/221221 : ℚ) else (287360/1310309 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (568640/2433431 : ℚ); norm_num
    · show (0 : ℚ) < (49024/221221 : ℚ); norm_num
    · show (0 : ℚ) < (287360/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,13} : Finset ℕ).erase 7 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (568640/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_17_q5_11_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 11 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (49024/221221 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_17_q5_7_13 he'
    · have hS : ({7,11,13} : Finset ℕ).erase 13 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (287360/1310309 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_17_q5_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (74240/347633 : ℚ) ≤ (568640/2433431 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((568640/2433431 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (74240/347633 : ℚ) ≤ (49024/221221 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((49024/221221 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (74240/347633 : ℚ) ≤ (287360/1310309 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((287360/1310309 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (4810240/22275253 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (4810240/22275253 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (751360/3182179 : ℚ) else if p = 11 then (453632/2025023 : ℚ) else (287360/1310309 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (751360/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (453632/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (287360/1310309 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (751360/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_13_17_q5_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (453632/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_13_17_q5_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (287360/1310309 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_13_17_q5_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (4810240/22275253 : ℚ) ≤ (751360/3182179 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((751360/3182179 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (4810240/22275253 : ℚ) ≤ (453632/2025023 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((453632/2025023 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (4810240/22275253 : ℚ) ≤ (287360/1310309 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((287360/1310309 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (117248/537251 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (117248/537251 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (896768/3760757 : ℚ) else if p = 13 then (453632/2025023 : ℚ) else (49024/221221 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (896768/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (453632/2025023 : ℚ); norm_num
    · show (0 : ℚ) < (49024/221221 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (896768/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_11_13_17_q5_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (453632/2025023 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_13_17_q5_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (49024/221221 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_11_13_17_q5_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (117248/537251 : ℚ) ≤ (896768/3760757 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((896768/3760757 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (117248/537251 : ℚ) ≤ (453632/2025023 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((453632/2025023 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (117248/537251 : ℚ) ≤ (49024/221221 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((49024/221221 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (9525760/41368327 : ℚ) ≤ w15Pi {11,13,17} e := by
  apply w15_gap_step (S := {11,13,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (9525760/41368327 : ℚ)) (LB := (fun p => if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 11 then 0 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (896768/3760757 : ℚ) else if p = 13 then (751360/3182179 : ℚ) else (568640/2433431 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (896768/3760757 : ℚ); norm_num
    · show (0 : ℚ) < (751360/3182179 : ℚ); norm_num
    · show (0 : ℚ) < (568640/2433431 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({11,13,17} : Finset ℕ).erase 11 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (896768/3760757 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_11_13_17_q5_13_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 13 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (751360/3182179 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_13_17_q5_11_17 he'
    · have hS : ({11,13,17} : Finset ℕ).erase 17 = {11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (568640/2433431 : ℚ) ≤ w15Pi {11,13} e'
      exact w18gap_A1_7_11_13_17_q5_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (9525760/41368327 : ℚ) ≤ (896768/3760757 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((896768/3760757 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (9525760/41368327 : ℚ) ≤ (751360/3182179 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((751360/3182179 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (9525760/41368327 : ℚ) ≤ (568640/2433431 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((568640/2433431 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_13_17_q5_7_11_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,13,17} e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (8696320/41368327 : ℚ) ≤ w15Pi {7,11,13,17} e := by
  apply w15_gap_step (S := {7,11,13,17}) (δ := w18delta_A1_7_11_13_17_q5) (γnew := (8696320/41368327 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (9525760/41368327 : ℚ) else if p = 11 then (117248/537251 : ℚ) else if p = 13 then (4810240/22275253 : ℚ) else (74240/347633 : ℚ)))
  · norm_num [w18delta_A1_7_11_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (0 : ℚ) < (9525760/41368327 : ℚ); norm_num
    · show (0 : ℚ) < (117248/537251 : ℚ); norm_num
    · show (0 : ℚ) < (4810240/22275253 : ℚ); norm_num
    · show (0 : ℚ) < (74240/347633 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · have hS : ({7,11,13,17} : Finset ℕ).erase 7 = {11,13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,13,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (9525760/41368327 : ℚ) ≤ w15Pi {11,13,17} e'
      exact w18gap_A1_7_11_13_17_q5_11_13_17 he'
    · have hS : ({7,11,13,17} : Finset ℕ).erase 11 = {7,13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (117248/537251 : ℚ) ≤ w15Pi {7,13,17} e'
      exact w18gap_A1_7_11_13_17_q5_7_13_17 he'
    · have hS : ({7,11,13,17} : Finset ℕ).erase 13 = {7,11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11,17} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (4810240/22275253 : ℚ) ≤ w15Pi {7,11,17} e'
      exact w18gap_A1_7_11_13_17_q5_7_11_17 he'
    · have hS : ({7,11,13,17} : Finset ℕ).erase 17 = {7,11,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11,13} e' ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (74240/347633 : ℚ) ≤ w15Pi {7,11,13} e'
      exact w18gap_A1_7_11_13_17_q5_7_11_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_7_11_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · show (8696320/41368327 : ℚ) ≤ (9525760/41368327 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((9525760/41368327 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (8696320/41368327 : ℚ) ≤ (117248/537251 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((117248/537251 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (8696320/41368327 : ℚ) ≤ (4810240/22275253 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4810240/22275253 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
    · show (8696320/41368327 : ℚ) ≤ (74240/347633 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((74240/347633 : ℚ) + (1 - w18delta_A1_7_11_13_17_q5)); norm_num [w18delta_A1_7_11_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_13_17_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_13_17_q5 ∨ 1 - w18delta_A1_7_11_13_17_q5 + (8696320/41368327 : ℚ) ≤ w15Pi (({3,7,11,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,13,17} : Finset ℕ).erase 3 = {7,11,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_13_17_q5_7_11_13_17 he

theorem w18win_A1_7_11_13_17_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,13,17}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_13_17_q5) (γ := (8696320/41368327 : ℚ)) (LBp := 1) (capp := 0) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_13_17_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_13_17_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_13_17_q5_3 hv1 hv2
  · have hS : ({3,7,11,13,17} : Finset ℕ).erase 3 = {7,11,13,17} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_11_17_q5 : ℚ := (727/3927 : ℚ)
theorem w18LBgt_A1_7_11_17_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_11_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_11_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_11_17_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_11_17_q5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (4528/27489 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q5_7 hv1 hv2) hv
  have hγ : (4528/27489 : ℚ) = w18delta_A1_7_11_17_q5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (7640/43197 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q5_11 hv1 hv2) hv
  have hγ : (7640/43197 : ℚ) = w18delta_A1_7_11_17_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (12128/66759 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_11_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_11_17_q5_17 hv1 hv2) hv
  have hγ : (12128/66759 : ℚ) = w18delta_A1_7_11_17_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_11_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_11_17_q5_7_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (47360/302379 : ℚ) ≤ w15Pi {7,11} e := by
  apply w15_gap_step (S := {7,11}) (δ := w18delta_A1_7_11_17_q5) (γnew := (47360/302379 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (7640/43197 : ℚ) else (4528/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (7640/43197 : ℚ); norm_num
    · show (0 : ℚ) < (4528/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,11} : Finset ℕ).erase 7 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (7640/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q5_11 he'
    · have hS : ({7,11} : Finset ℕ).erase 11 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (4528/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q5_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (47360/302379 : ℚ) ≤ (7640/43197 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((7640/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
    · show (47360/302379 : ℚ) ≤ (4528/27489 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((4528/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q5_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (75392/467313 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_11_17_q5) (γnew := (75392/467313 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (12128/66759 : ℚ) else (4528/27489 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (12128/66759 : ℚ); norm_num
    · show (0 : ℚ) < (4528/27489 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (12128/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q5_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (4528/27489 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_11_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (75392/467313 : ℚ) ≤ (12128/66759 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((12128/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
    · show (75392/467313 : ℚ) ≤ (4528/27489 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((4528/27489 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (127360/734349 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_7_11_17_q5) (γnew := (127360/734349 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (12128/66759 : ℚ) else (7640/43197 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (12128/66759 : ℚ); norm_num
    · show (0 : ℚ) < (7640/43197 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (12128/66759 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_11_17_q5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (7640/43197 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_7_11_17_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_11_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (127360/734349 : ℚ) ≤ (12128/66759 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((12128/66759 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
    · show (127360/734349 : ℚ) ≤ (7640/43197 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((7640/43197 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_11_17_q5_7_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,11,17} e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (787840/5140443 : ℚ) ≤ w15Pi {7,11,17} e := by
  apply w15_gap_step (S := {7,11,17}) (δ := w18delta_A1_7_11_17_q5) (γnew := (787840/5140443 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 11 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (127360/734349 : ℚ) else if p = 11 then (75392/467313 : ℚ) else (47360/302379 : ℚ)))
  · norm_num [w18delta_A1_7_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (127360/734349 : ℚ); norm_num
    · show (0 : ℚ) < (75392/467313 : ℚ); norm_num
    · show (0 : ℚ) < (47360/302379 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,11,17} : Finset ℕ).erase 7 = {11,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11,17} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (127360/734349 : ℚ) ≤ w15Pi {11,17} e'
      exact w18gap_A1_7_11_17_q5_11_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 11 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (75392/467313 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_11_17_q5_7_17 he'
    · have hS : ({7,11,17} : Finset ℕ).erase 17 = {7,11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,11} e' ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (47360/302379 : ℚ) ≤ w15Pi {7,11} e'
      exact w18gap_A1_7_11_17_q5_7_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_11_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_7_11_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (787840/5140443 : ℚ) ≤ (127360/734349 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((127360/734349 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
    · show (787840/5140443 : ℚ) ≤ (75392/467313 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((75392/467313 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
    · show (787840/5140443 : ℚ) ≤ (47360/302379 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((47360/302379 : ℚ) + (1 - w18delta_A1_7_11_17_q5)); norm_num [w18delta_A1_7_11_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_11_17_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_11_17_q5 ∨ 1 - w18delta_A1_7_11_17_q5 + (787840/5140443 : ℚ) ≤ w15Pi (({3,7,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_11_17_q5_7_11_17 he

theorem w18win_A1_7_11_17_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,11,17}) (p := 3) (Iinf := ∏ p ∈ ({3,7,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_11_17_q5) (γ := (787840/5140443 : ℚ)) (LBp := 1) (capp := 0) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_11_17_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_11_17_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_11_17_q5_3 hv1 hv2
  · have hS : ({3,7,11,17} : Finset ℕ).erase 3 = {7,11,17} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_13_17_q5 : ℚ := (267/1547 : ℚ)
theorem w18LBgt_A1_7_13_17_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q5_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q5 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_13_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_13_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_13_17_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_7_13_17_q5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (1648/10829 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q5_7 hv1 hv2) hv
  have hγ : (1648/10829 : ℚ) = w18delta_A1_7_13_17_q5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q5_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (3352/20111 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q5_13 hv1 hv2) hv
  have hγ : (3352/20111 : ℚ) = w18delta_A1_7_13_17_q5 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (4448/26299 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_13_17_q5_17 hv1 hv2) hv
  have hγ : (4448/26299 : ℚ) = w18delta_A1_7_13_17_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_13_17_q5_7_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (2944/20111 : ℚ) ≤ w15Pi {7,13} e := by
  apply w15_gap_step (S := {7,13}) (δ := w18delta_A1_7_13_17_q5) (γnew := (2944/20111 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (3352/20111 : ℚ) else (1648/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (3352/20111 : ℚ); norm_num
    · show (0 : ℚ) < (1648/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,13} : Finset ℕ).erase 7 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (3352/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q5_13 he'
    · have hS : ({7,13} : Finset ℕ).erase 13 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (1648/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (2944/20111 : ℚ) ≤ (3352/20111 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((3352/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
    · show (2944/20111 : ℚ) ≤ (1648/10829 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((1648/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q5_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (27392/184093 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_13_17_q5) (γnew := (27392/184093 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (4448/26299 : ℚ) else (1648/10829 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4448/26299 : ℚ); norm_num
    · show (0 : ℚ) < (1648/10829 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (4448/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q5_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (1648/10829 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_13_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (27392/184093 : ℚ) ≤ (4448/26299 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((4448/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
    · show (27392/184093 : ℚ) ≤ (1648/10829 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((1648/10829 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q5_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (55808/341887 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_7_13_17_q5) (γnew := (55808/341887 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (4448/26299 : ℚ) else (3352/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (4448/26299 : ℚ); norm_num
    · show (0 : ℚ) < (3352/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (4448/26299 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_13_17_q5_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (3352/20111 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_7_13_17_q5_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (55808/341887 : ℚ) ≤ (4448/26299 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((4448/26299 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
    · show (55808/341887 : ℚ) ≤ (3352/20111 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((3352/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_7_13_17_q5_7_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,13,17} e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (48896/341887 : ℚ) ≤ w15Pi {7,13,17} e := by
  apply w15_gap_step (S := {7,13,17}) (δ := w18delta_A1_7_13_17_q5) (γnew := (48896/341887 : ℚ)) (LB := (fun p => if p = 7 then 1 else if p = 13 then 1 else 1)) (B := (fun p => if p = 7 then 0 else if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (55808/341887 : ℚ) else if p = 13 then (27392/184093 : ℚ) else (2944/20111 : ℚ)))
  · norm_num [w18delta_A1_7_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (55808/341887 : ℚ); norm_num
    · show (0 : ℚ) < (27392/184093 : ℚ); norm_num
    · show (0 : ℚ) < (2944/20111 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hS : ({7,13,17} : Finset ℕ).erase 7 = {13,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13,17} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (55808/341887 : ℚ) ≤ w15Pi {13,17} e'
      exact w18gap_A1_7_13_17_q5_13_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 13 = {7,17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,17} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (27392/184093 : ℚ) ≤ w15Pi {7,17} e'
      exact w18gap_A1_7_13_17_q5_7_17 he'
    · have hS : ({7,13,17} : Finset ℕ).erase 17 = {7,13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7,13} e' ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (2944/20111 : ℚ) ≤ w15Pi {7,13} e'
      exact w18gap_A1_7_13_17_q5_7_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBgt_A1_7_13_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_7_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (48896/341887 : ℚ) ≤ (55808/341887 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((55808/341887 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
    · show (48896/341887 : ℚ) ≤ (27392/184093 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((27392/184093 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
    · show (48896/341887 : ℚ) ≤ (2944/20111 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((2944/20111 : ℚ) + (1 - w18delta_A1_7_13_17_q5)); norm_num [w18delta_A1_7_13_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_13_17_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_13_17_q5 ∨ 1 - w18delta_A1_7_13_17_q5 + (48896/341887 : ℚ) ≤ w15Pi (({3,7,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_13_17_q5_7_13_17 he

theorem w18win_A1_7_13_17_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,13,17}) (p := 3) (Iinf := ∏ p ∈ ({3,7,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_13_17_q5) (γ := (48896/341887 : ℚ)) (LBp := 1) (capp := 0) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_13_17_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_13_17_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_13_17_q5_3 hv1 hv2
  · have hS : ({3,7,13,17} : Finset ℕ).erase 3 = {7,13,17} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_7_17_q5 : ℚ := (37/357 : ℚ)
theorem w18LBgt_A1_7_17_q5_7 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_17_q5 ≤ 1 / (7 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_7_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_7_17_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_7_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_7_17_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_7_17_q5]

theorem w18gap_A1_7_17_q5_7 {e : ℕ → ℕ} (he : ∀ p ∈ ({7} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7} e ≤ 1 - w18delta_A1_7_17_q5 ∨ 1 - w18delta_A1_7_17_q5 + (208/2499 : ℚ) ≤ w15Pi {7} e := by
  have hv := he 7 (by decide)
  have h := w15_gap_singleton (p := 7) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_17_q5_7 hv1 hv2) hv
  have hγ : (208/2499 : ℚ) = w18delta_A1_7_17_q5 - 1 / (7 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_17_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_7_17_q5 ∨ 1 - w18delta_A1_7_17_q5 + (608/6069 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_7_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_7_17_q5_17 hv1 hv2) hv
  have hγ : (608/6069 : ℚ) = w18delta_A1_7_17_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_7_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_7_17_q5_7_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({7,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {7,17} e ≤ 1 - w18delta_A1_7_17_q5 ∨ 1 - w18delta_A1_7_17_q5 + (3392/42483 : ℚ) ≤ w15Pi {7,17} e := by
  apply w15_gap_step (S := {7,17}) (δ := w18delta_A1_7_17_q5) (γnew := (3392/42483 : ℚ)) (LB := (fun p => if p = 7 then 1 else 1)) (B := (fun p => if p = 7 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 7 then (608/6069 : ℚ) else (208/2499 : ℚ)))
  · norm_num [w18delta_A1_7_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (608/6069 : ℚ); norm_num
    · show (0 : ℚ) < (208/2499 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({7,17} : Finset ℕ).erase 7 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_7_17_q5 ∨ 1 - w18delta_A1_7_17_q5 + (608/6069 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_7_17_q5_17 he'
    · have hS : ({7,17} : Finset ℕ).erase 17 = {7} := by decide
      rw [hS] at he' ⊢
      show w15Pi {7} e' ≤ 1 - w18delta_A1_7_17_q5 ∨ 1 - w18delta_A1_7_17_q5 + (208/2499 : ℚ) ≤ w15Pi {7} e'
      exact w18gap_A1_7_17_q5_7 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_7_17_q5_7 hv1 hv2
    · exact w18LBgt_A1_7_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3392/42483 : ℚ) ≤ (608/6069 : ℚ) - (1 / (7 : ℚ) ^ (0 + 2)) * ((608/6069 : ℚ) + (1 - w18delta_A1_7_17_q5)); norm_num [w18delta_A1_7_17_q5]
    · show (3392/42483 : ℚ) ≤ (208/2499 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((208/2499 : ℚ) + (1 - w18delta_A1_7_17_q5)); norm_num [w18delta_A1_7_17_q5]
  · intro e' he'
    have h7L : (1 : ℕ) ≤ e' 7 := (he' 7 (by decide)).1
    have h7R : e' 7 ≤ (0 : ℕ) := (he' 7 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_7_17_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,7,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,7,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_7_17_q5 ∨ 1 - w18delta_A1_7_17_q5 + (3392/42483 : ℚ) ≤ w15Pi (({3,7,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_7_17_q5_7_17 he

theorem w18win_A1_7_17_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,7,17} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,7,17}) (p := 3) (Iinf := ∏ p ∈ ({3,7,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_7_17_q5) (γ := (3392/42483 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_7_17_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_7_17_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_7_17_q5_3 hv1 hv2
  · have hS : ({3,7,17} : Finset ℕ).erase 3 = {7,17} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_11_13_q5 : ℚ := (29/429 : ℚ)
theorem w18LBgt_A1_11_13_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_11_13_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_11_13_q5_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_11_13_q5 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_11_13_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_11_13_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_11_13_q5]

theorem w18gap_A1_11_13_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_11_13_q5 ∨ 1 - w18delta_A1_11_13_q5 + (280/4719 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_11_13_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_11_13_q5_11 hv1 hv2) hv
  have hγ : (280/4719 : ℚ) = w18delta_A1_11_13_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_11_13_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_11_13_q5_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_11_13_q5 ∨ 1 - w18delta_A1_11_13_q5 + (344/5577 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_11_13_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_11_13_q5_13 hv1 hv2) hv
  have hγ : (344/5577 : ℚ) = w18delta_A1_11_13_q5 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_11_13_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_11_13_q5_11_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,13} e ≤ 1 - w18delta_A1_11_13_q5 ∨ 1 - w18delta_A1_11_13_q5 + (3280/61347 : ℚ) ≤ w15Pi {11,13} e := by
  apply w15_gap_step (S := {11,13}) (δ := w18delta_A1_11_13_q5) (γnew := (3280/61347 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (344/5577 : ℚ) else (280/4719 : ℚ)))
  · norm_num [w18delta_A1_11_13_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (344/5577 : ℚ); norm_num
    · show (0 : ℚ) < (280/4719 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,13} : Finset ℕ).erase 11 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_11_13_q5 ∨ 1 - w18delta_A1_11_13_q5 + (344/5577 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_11_13_q5_13 he'
    · have hS : ({11,13} : Finset ℕ).erase 13 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_11_13_q5 ∨ 1 - w18delta_A1_11_13_q5 + (280/4719 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_11_13_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_11_13_q5_11 hv1 hv2
    · exact w18LBgt_A1_11_13_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3280/61347 : ℚ) ≤ (344/5577 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((344/5577 : ℚ) + (1 - w18delta_A1_11_13_q5)); norm_num [w18delta_A1_11_13_q5]
    · show (3280/61347 : ℚ) ≤ (280/4719 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((280/4719 : ℚ) + (1 - w18delta_A1_11_13_q5)); norm_num [w18delta_A1_11_13_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_11_13_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,13} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,13} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_11_13_q5 ∨ 1 - w18delta_A1_11_13_q5 + (3280/61347 : ℚ) ≤ w15Pi (({3,11,13} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_11_13_q5_11_13 he

theorem w18win_A1_11_13_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,13} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52) (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_capLB_false (Sall := {3,11,13}) (p := 3) (Iinf := ∏ p ∈ ({3,11,13} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_11_13_q5) (γ := (3280/61347 : ℚ)) (LBp := 2) (capp := 1) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_11_13_q5]
  · decide
  · norm_num
  · intro e he
    exact w18capgap_A1_11_13_q5_3 he
  · intro v hv1 hv2
    exact w18LBle_A1_11_13_q5_3 hv1 hv2
  · have hS : ({3,11,13} : Finset ℕ).erase 3 = {11,13} := by decide
    rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · norm_num

def w18delta_A1_11_17_q5 : ℚ := (83/1683 : ℚ)
theorem w18LBgt_A1_11_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_11_17_q5 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_11_17_q5]

theorem w18LBgt_A1_11_17_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_11_17_q5 ≤ 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_11_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_11_17_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_11_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2) :
    w18delta_A1_11_17_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hv : v = 1 := by omega
  rw [hv]; norm_num [w18delta_A1_11_17_q5]

theorem w18LBle_A1_11_17_q5_11 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_11_17_q5 < 1 / (11 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_11_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_11_17_q5 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_11_17_q5_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (62/5049 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 2) (δ := w18delta_A1_11_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_11_17_q5_3 hv1 hv2) hv
  have hγ : (62/5049 : ℚ) = w18delta_A1_11_17_q5 - 1 / (3 : ℚ) ^ (2 + 1) := by norm_num [w18delta_A1_11_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_11_17_q5_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11} e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (760/18513 : ℚ) ≤ w15Pi {11} e := by
  have hv := he 11 (by decide)
  have h := w15_gap_singleton (p := 11) (vmin := 1) (LB := 1) (δ := w18delta_A1_11_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_11_17_q5_11 hv1 hv2) hv
  have hγ : (760/18513 : ℚ) = w18delta_A1_11_17_q5 - 1 / (11 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_11_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_11_17_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (1312/28611 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_11_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_11_17_q5_17 hv1 hv2) hv
  have hγ : (1312/28611 : ℚ) = w18delta_A1_11_17_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_11_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_11_17_q5_3_11 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,11} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,11} e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (80/18513 : ℚ) ≤ w15Pi {3,11} e := by
  apply w15_gap_step (S := {3,11}) (δ := w18delta_A1_11_17_q5) (γnew := (80/18513 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 1)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (760/18513 : ℚ) else (62/5049 : ℚ)))
  · norm_num [w18delta_A1_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (760/18513 : ℚ); norm_num
    · show (0 : ℚ) < (62/5049 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,11} : Finset ℕ).erase 3 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (760/18513 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_11_17_q5_11 he'
    · have hS : ({3,11} : Finset ℕ).erase 11 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (62/5049 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_11_17_q5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_11_17_q5_3 hv1 hv2
    · exact w18LBgt_A1_11_17_q5_11 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (80/18513 : ℚ) ≤ (760/18513 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((760/18513 : ℚ) + (1 - w18delta_A1_11_17_q5)); norm_num [w18delta_A1_11_17_q5]
    · show (80/18513 : ℚ) ≤ (62/5049 : ℚ) - (1 / (11 : ℚ) ^ (1 + 2)) * ((62/5049 : ℚ) + (1 - w18delta_A1_11_17_q5)); norm_num [w18delta_A1_11_17_q5]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (1 : ℕ) := (he' 11 (by decide)).2
    unfold w15Pi
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3v : e' 3 = 2 := by omega
    have h11v : e' 11 = 1 := by omega
    rw [h3v,h11v] <;> norm_num [w18delta_A1_11_17_q5]
  · exact he

theorem w18gap_A1_11_17_q5_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (256/28611 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_11_17_q5) (γnew := (256/28611 : ℚ)) (LB := (fun p => if p = 3 then 2 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (1312/28611 : ℚ) else (62/5049 : ℚ)))
  · norm_num [w18delta_A1_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1312/28611 : ℚ); norm_num
    · show (0 : ℚ) < (62/5049 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (1312/28611 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_11_17_q5_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (62/5049 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_11_17_q5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_11_17_q5_3 hv1 hv2
    · exact w18LBgt_A1_11_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (256/28611 : ℚ) ≤ (1312/28611 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((1312/28611 : ℚ) + (1 - w18delta_A1_11_17_q5)); norm_num [w18delta_A1_11_17_q5]
    · show (256/28611 : ℚ) ≤ (62/5049 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((62/5049 : ℚ) + (1 - w18delta_A1_11_17_q5)); norm_num [w18delta_A1_11_17_q5]
  · intro e' he'
    have h3L : (2 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_11_17_q5_11_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({11,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {11,17} e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (11840/314721 : ℚ) ≤ w15Pi {11,17} e := by
  apply w15_gap_step (S := {11,17}) (δ := w18delta_A1_11_17_q5) (γnew := (11840/314721 : ℚ)) (LB := (fun p => if p = 11 then 1 else 1)) (B := (fun p => if p = 11 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 11 then (1312/28611 : ℚ) else (760/18513 : ℚ)))
  · norm_num [w18delta_A1_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (1312/28611 : ℚ); norm_num
    · show (0 : ℚ) < (760/18513 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({11,17} : Finset ℕ).erase 11 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (1312/28611 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_11_17_q5_17 he'
    · have hS : ({11,17} : Finset ℕ).erase 17 = {11} := by decide
      rw [hS] at he' ⊢
      show w15Pi {11} e' ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (760/18513 : ℚ) ≤ w15Pi {11} e'
      exact w18gap_A1_11_17_q5_11 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_11_17_q5_11 hv1 hv2
    · exact w18LBgt_A1_11_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (11840/314721 : ℚ) ≤ (1312/28611 : ℚ) - (1 / (11 : ℚ) ^ (0 + 2)) * ((1312/28611 : ℚ) + (1 - w18delta_A1_11_17_q5)); norm_num [w18delta_A1_11_17_q5]
    · show (11840/314721 : ℚ) ≤ (760/18513 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((760/18513 : ℚ) + (1 - w18delta_A1_11_17_q5)); norm_num [w18delta_A1_11_17_q5]
  · intro e' he'
    have h11L : (1 : ℕ) ≤ e' 11 := (he' 11 (by decide)).1
    have h11R : e' 11 ≤ (0 : ℕ) := (he' 11 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_11_17_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,11,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (11840/314721 : ℚ) ≤ w15Pi (({3,11,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,11,17} : Finset ℕ).erase 3 = {11,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_11_17_q5_11_17 he

theorem w18capgap_A1_11_17_q5_11 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17} : Finset ℕ).erase 11, 1 ≤ e i) :
    w15Pi (({3,11,17} : Finset ℕ).erase 11) e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (256/28611 : ℚ) ≤ w15Pi (({3,11,17} : Finset ℕ).erase 11) e := by
  have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_11_17_q5_3_17 he

theorem w18capgap_A1_11_17_q5_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,11,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,11,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_11_17_q5 ∨ 1 - w18delta_A1_11_17_q5 + (80/18513 : ℚ) ≤ w15Pi (({3,11,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_11_17_q5_3_11 he

theorem w18win_A1_11_17_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,11,17} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 5 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,11,17}) (Iinf := ∏ p ∈ ({3,11,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_11_17_q5) (γf := (fun p => if p = 3 then (11840/314721 : ℚ) else if p = 11 then (256/28611 : ℚ) else (80/18513 : ℚ))) (LBf := (fun p => if p = 3 then 2 else if p = 11 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 11 then 1 else 1)) (MOf := fun e => ∏ p ∈ {3,11,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,11,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_11_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (11840/314721 : ℚ); norm_num
    · show (0 : ℚ) < (256/28611 : ℚ); norm_num
    · show (0 : ℚ) < (80/18513 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18capgap_A1_11_17_q5_3 he
    · exact w18capgap_A1_11_17_q5_11 he
    · exact w18capgap_A1_11_17_q5_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBle_A1_11_17_q5_3 hv1 hv2
    · exact w18LBle_A1_11_17_q5_11 hv1 hv2
    · exact w18LBle_A1_11_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,11,17} : Finset ℕ).erase 11 = {3,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,11,17} : Finset ℕ).erase 17 = {3,11} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,11,17}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,11,17}, w15sigp p (M'.factorization p)) = sigma M'
    rw [← hsupp, w15_sigma_eq_prod hM'0]
    apply Finset.prod_congr rfl
    intro p hp
    unfold w15sigp
    exact (sigma_prime_pow_sum (Nat.prime_of_mem_primeFactors hp)).symm
  · intro e he
    have h31 : (2 : ℕ) ≤ e 3 := (he 3 (by decide)).1
    have h32 : e 3 ≤ (1 : ℕ) := (he 3 (by decide)).2
    omega

def w18delta_A1_13_17_q5 : ℚ := (23/663 : ℚ)
theorem w18LBgt_A1_13_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_13_17_q5 ≤ 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_13_17_q5]

theorem w18LBgt_A1_13_17_q5_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_13_17_q5 ≤ 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBgt_A1_13_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_13_17_q5 ≤ 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_13_17_q5_3 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 3) :
    w18delta_A1_13_17_q5 < 1 / (3 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  have hvcases : v = 1 ∨ v = 2 := by omega
  rcases hvcases with hv|hv <;> rw [hv] <;> norm_num [w18delta_A1_13_17_q5]

theorem w18LBle_A1_13_17_q5_13 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_13_17_q5 < 1 / (13 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18LBle_A1_13_17_q5_17 {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 1) :
    w18delta_A1_13_17_q5 < 1 / (17 : ℚ) ^ (v + 1) := by
  have hv1' : 1 ≤ v := hv1
  omega

theorem w18gap_A1_13_17_q5_3 {e : ℕ → ℕ} (he : ∀ p ∈ ({3} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3} e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (400/17901 : ℚ) ≤ w15Pi {3} e := by
  have hv := he 3 (by decide)
  have h := w15_gap_singleton (p := 3) (vmin := 1) (LB := 3) (δ := w18delta_A1_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_13_17_q5_3 hv1 hv2) hv
  have hγ : (400/17901 : ℚ) = w18delta_A1_13_17_q5 - 1 / (3 : ℚ) ^ (3 + 1) := by norm_num [w18delta_A1_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_13_17_q5_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13} e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (248/8619 : ℚ) ≤ w15Pi {13} e := by
  have hv := he 13 (by decide)
  have h := w15_gap_singleton (p := 13) (vmin := 1) (LB := 1) (δ := w18delta_A1_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_13_17_q5_13 hv1 hv2) hv
  have hγ : (248/8619 : ℚ) = w18delta_A1_13_17_q5 - 1 / (13 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_13_17_q5_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {17} e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (352/11271 : ℚ) ≤ w15Pi {17} e := by
  have hv := he 17 (by decide)
  have h := w15_gap_singleton (p := 17) (vmin := 1) (LB := 1) (δ := w18delta_A1_13_17_q5) (by norm_num) (fun v hv1 hv2 => w18LBgt_A1_13_17_q5_17 hv1 hv2) hv
  have hγ : (352/11271 : ℚ) = w18delta_A1_13_17_q5 - 1 / (17 : ℚ) ^ (1 + 1) := by norm_num [w18delta_A1_13_17_q5]
  unfold w15Pi
  rw [Finset.prod_singleton, hγ]
  exact h

theorem w18gap_A1_13_17_q5_3_13 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,13} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,13} e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (1280/77571 : ℚ) ≤ w15Pi {3,13} e := by
  apply w15_gap_step (S := {3,13}) (δ := w18delta_A1_13_17_q5) (γnew := (1280/77571 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (248/8619 : ℚ) else (400/17901 : ℚ)))
  · norm_num [w18delta_A1_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (248/8619 : ℚ); norm_num
    · show (0 : ℚ) < (400/17901 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,13} : Finset ℕ).erase 3 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (248/8619 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_13_17_q5_13 he'
    · have hS : ({3,13} : Finset ℕ).erase 13 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (400/17901 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_13_17_q5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_13_17_q5_3 hv1 hv2
    · exact w18LBgt_A1_13_17_q5_13 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (1280/77571 : ℚ) ≤ (248/8619 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((248/8619 : ℚ) + (1 - w18delta_A1_13_17_q5)); norm_num [w18delta_A1_13_17_q5]
    · show (1280/77571 : ℚ) ≤ (400/17901 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((400/17901 : ℚ) + (1 - w18delta_A1_13_17_q5)); norm_num [w18delta_A1_13_17_q5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_13_17_q5_3_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({3,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {3,17} e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (640/33813 : ℚ) ≤ w15Pi {3,17} e := by
  apply w15_gap_step (S := {3,17}) (δ := w18delta_A1_13_17_q5) (γnew := (640/33813 : ℚ)) (LB := (fun p => if p = 3 then 3 else 1)) (B := (fun p => if p = 3 then 2 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 3 then (352/11271 : ℚ) else (400/17901 : ℚ)))
  · norm_num [w18delta_A1_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (352/11271 : ℚ); norm_num
    · show (0 : ℚ) < (400/17901 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({3,17} : Finset ℕ).erase 3 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (352/11271 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_13_17_q5_17 he'
    · have hS : ({3,17} : Finset ℕ).erase 17 = {3} := by decide
      rw [hS] at he' ⊢
      show w15Pi {3} e' ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (400/17901 : ℚ) ≤ w15Pi {3} e'
      exact w18gap_A1_13_17_q5_3 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_13_17_q5_3 hv1 hv2
    · exact w18LBgt_A1_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (640/33813 : ℚ) ≤ (352/11271 : ℚ) - (1 / (3 : ℚ) ^ (2 + 2)) * ((352/11271 : ℚ) + (1 - w18delta_A1_13_17_q5)); norm_num [w18delta_A1_13_17_q5]
    · show (640/33813 : ℚ) ≤ (400/17901 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((400/17901 : ℚ) + (1 - w18delta_A1_13_17_q5)); norm_num [w18delta_A1_13_17_q5]
  · intro e' he'
    have h3L : (3 : ℕ) ≤ e' 3 := (he' 3 (by decide)).1
    have h3R : e' 3 ≤ (2 : ℕ) := (he' 3 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18gap_A1_13_17_q5_13_17 {e : ℕ → ℕ} (he : ∀ p ∈ ({13,17} : Finset ℕ), 1 ≤ e p) :
    w15Pi {13,17} e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (3712/146523 : ℚ) ≤ w15Pi {13,17} e := by
  apply w15_gap_step (S := {13,17}) (δ := w18delta_A1_13_17_q5) (γnew := (3712/146523 : ℚ)) (LB := (fun p => if p = 13 then 1 else 1)) (B := (fun p => if p = 13 then 0 else 0)) (vmin := fun _ => 1) (γsub := (fun p => if p = 13 then (352/11271 : ℚ) else (248/8619 : ℚ)))
  · norm_num [w18delta_A1_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (0 : ℚ) < (352/11271 : ℚ); norm_num
    · show (0 : ℚ) < (248/8619 : ℚ); norm_num
  · intro p hp e' he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · have hS : ({13,17} : Finset ℕ).erase 13 = {17} := by decide
      rw [hS] at he' ⊢
      show w15Pi {17} e' ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (352/11271 : ℚ) ≤ w15Pi {17} e'
      exact w18gap_A1_13_17_q5_17 he'
    · have hS : ({13,17} : Finset ℕ).erase 17 = {13} := by decide
      rw [hS] at he' ⊢
      show w15Pi {13} e' ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (248/8619 : ℚ) ≤ w15Pi {13} e'
      exact w18gap_A1_13_17_q5_13 he'
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact w18LBgt_A1_13_17_q5_13 hv1 hv2
    · exact w18LBgt_A1_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · show (3712/146523 : ℚ) ≤ (352/11271 : ℚ) - (1 / (13 : ℚ) ^ (0 + 2)) * ((352/11271 : ℚ) + (1 - w18delta_A1_13_17_q5)); norm_num [w18delta_A1_13_17_q5]
    · show (3712/146523 : ℚ) ≤ (248/8619 : ℚ) - (1 / (17 : ℚ) ^ (0 + 2)) * ((248/8619 : ℚ) + (1 - w18delta_A1_13_17_q5)); norm_num [w18delta_A1_13_17_q5]
  · intro e' he'
    have h13L : (1 : ℕ) ≤ e' 13 := (he' 13 (by decide)).1
    have h13R : e' 13 ≤ (0 : ℕ) := (he' 13 (by decide)).2
    have h17L : (1 : ℕ) ≤ e' 17 := (he' 17 (by decide)).1
    have h17R : e' 17 ≤ (0 : ℕ) := (he' 17 (by decide)).2
    omega
  · exact he

theorem w18capgap_A1_13_17_q5_3 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,13,17} : Finset ℕ).erase 3, 1 ≤ e i) :
    w15Pi (({3,13,17} : Finset ℕ).erase 3) e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (3712/146523 : ℚ) ≤ w15Pi (({3,13,17} : Finset ℕ).erase 3) e := by
  have hS : ({3,13,17} : Finset ℕ).erase 3 = {13,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_13_17_q5_13_17 he

theorem w18capgap_A1_13_17_q5_13 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,13,17} : Finset ℕ).erase 13, 1 ≤ e i) :
    w15Pi (({3,13,17} : Finset ℕ).erase 13) e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (640/33813 : ℚ) ≤ w15Pi (({3,13,17} : Finset ℕ).erase 13) e := by
  have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_13_17_q5_3_17 he

theorem w18capgap_A1_13_17_q5_17 {e : ℕ → ℕ} (he : ∀ i ∈ ({3,13,17} : Finset ℕ).erase 17, 1 ≤ e i) :
    w15Pi (({3,13,17} : Finset ℕ).erase 17) e ≤ 1 - w18delta_A1_13_17_q5 ∨ 1 - w18delta_A1_13_17_q5 + (1280/77571 : ℚ) ≤ w15Pi (({3,13,17} : Finset ℕ).erase 17) e := by
  have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
  rw [hS] at he ⊢
  exact w18gap_A1_13_17_q5_3_13 he

theorem w18win_A1_13_17_q5 {M' : ℕ} (hq : Nat.Prime 5) (hqM' : ¬5 ∣ M') (hM'0 : M' ≠ 0)
    (hsupp : M'.primeFactors = ({3,13,17} : Finset ℕ))
    (hE0 : 0 ≤ ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ))
    (hE52 : ((5 : ℚ) + 1) * (sigma M' : ℚ) - 2 * (5 : ℚ) * (M' : ℚ) ≤ 52)
    (hbig : 100000000 < 5 * M') (hv3le : M'.factorization 3 ≤ 1) : False := by
  refine w18_combo_false (Sall := {3,13,17}) (Iinf := ∏ p ∈ ({3,13,17} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) (δ := w18delta_A1_13_17_q5) (γf := (fun p => if p = 3 then (3712/146523 : ℚ) else if p = 13 then (640/33813 : ℚ) else (1280/77571 : ℚ))) (LBf := (fun p => if p = 3 then 3 else if p = 13 then 1 else 1)) (capf := (fun p => if p = 3 then 1 else if p = 13 then 0 else 0)) (MOf := fun e => ∏ p ∈ {3,13,17}, p ^ e p) (SOf := fun e => ∏ p ∈ {3,13,17}, w15sigp p (e p)) hq hqM' hM'0 hsupp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE0 hE52 hbig ?_ ?_ ?_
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
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [w18delta_A1_13_17_q5]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · show (0 : ℚ) < (3712/146523 : ℚ); norm_num
    · show (0 : ℚ) < (640/33813 : ℚ); norm_num
    · show (0 : ℚ) < (1280/77571 : ℚ); norm_num
  · intro p hp e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18capgap_A1_13_17_q5_3 he
    · exact w18capgap_A1_13_17_q5_13 he
    · exact w18capgap_A1_13_17_q5_17 he
  · intro p hp v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact w18LBle_A1_13_17_q5_3 hv1 hv2
    · exact w18LBle_A1_13_17_q5_13 hv1 hv2
    · exact w18LBle_A1_13_17_q5_17 hv1 hv2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · left
      show M'.factorization 3 ≤ 1
      exact hv3le
    · right
      have hS : ({3,13,17} : Finset ℕ).erase 13 = {3,17} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
    · right
      have hS : ({3,13,17} : Finset ℕ).erase 17 = {3,13} := by decide
      rw [hS, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
  · show (∏ p ∈ {3,13,17}, p ^ M'.factorization p) = M'
    rw [← hsupp]
    exact (Nat.prod_primeFactors_pow_factorization hM'0).symm
  · show (∏ p ∈ {3,13,17}, w15sigp p (M'.factorization p)) = sigma M'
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
theorem w18_windowQ_betaA_q5 (hgr : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → 2 * D ≤ sigma D → sigma D ≤ 2 * D + 52 → q ∣ D → (∃ D', D = q * D' ∧ (D'.primeFactors, q) ∈ [(({3,7,11} : Finset ℕ), 5), (({3,7,13} : Finset ℕ), 5), (({3,11,13,17} : Finset ℕ), 5), (({3,7,11,13,17} : Finset ℕ), 19), (({3,7,11,13,17} : Finset ℕ), 23), (({3,7,11,13,17} : Finset ℕ), 29), (({3,7,11,13,17} : Finset ℕ), 31), (({3,7,11,13,17} : Finset ℕ), 37), (({3,7,11,13,17} : Finset ℕ), 41), (({3,7,11,13,17} : Finset ℕ), 43), (({3,7,11,13,17} : Finset ℕ), 47), (({3,7,11,13,17} : Finset ℕ), 53), (({3,7,11,13,17} : Finset ℕ), 59), (({3,7,11,13,17} : Finset ℕ), 61)]) → (77 : ℤ) ≤ slack (M * q) D) : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    q ∈ ([5] : List ℕ) → ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D →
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
  rcases hqmem with rfl
  · -- q = 5
    by_cases hthr : (∏ p ∈ D'.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 * (5 : ℚ) / ((5 : ℚ) + 1)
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
        exact False.elim (w18win_A1_7_11_13_17_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_7_11_13_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_7_11_17_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact hgr M 5 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_13_17_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact hgr M 5 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_7_17_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_7_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact hgr M 5 hadm0 hpmax hβ D hD hgt hres hge hle (by rw [hDeq]; exact dvd_mul_right _ _) ⟨D', hDeq, by rw [hsupp]; decide⟩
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
        exact False.elim (w18win_A1_11_13_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hv3le)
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
        exact False.elim (w18win_A1_11_17_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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
        exact False.elim (w18win_A1_13_17_q5 hq hqnD' hD'0 hsupp (by exact_mod_cast hE0) (by exact_mod_cast hE52) hbig hv3le)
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