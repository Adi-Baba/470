import Erdos470.StepCost53h7
import Erdos470.StepCost53h8
import Erdos470.StepCost53h9
import Erdos470.StepCost53h10
import Erdos470.StepCost53h11
import Erdos470.StepCost53h12
import Erdos470.StepCost53h13
import Erdos470.StepCost53h14
import Erdos470.StepCost53h15
import Erdos470.StepCost53h16
import Erdos470.StepCost53h17
import Erdos470.StepCost53h18
import Erdos470.StepCost53h19
import Erdos470.StepCost53h20
import Erdos470.StepCost53h21
import Erdos470.StepCost53h21b
import Erdos470.StepCost53h21c
import Erdos470.StepCost53h21d
import Erdos470.StepCost53h21e
import Erdos470.StepCost53h22
import Erdos470.StepCost53h23
import Erdos470.StepCost53h24
import Erdos470.StepCost53h25
import Erdos470.StepCost53h25b
import Erdos470.StepCost53h25c
import Erdos470.StepCost53h25d
import Mathlib.Tactic

namespace Erdos470



open Finset

theorem w20StepGapA : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaA M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → sigma D + 2 ≤ 2 * D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  intro M q hadm hpmax hβ D hDmem hgt hres hσ2
  have hadm2 := hadm
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm2
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
  have hqmem : q ∈ w12QsA := w20_q_mem_betaA hadm hpmax hβ
  by_cases hqD : q ∣ D
  · obtain ⟨D', hDeq⟩ := hqD
    have hD'0 : D' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDeq
      exact hDne hDeq
    have hD'dvdM : D' ∣ M := by
      have h1 : q * D' ∣ q * M := by
        have htmp := hDdvdMq
        rw [hDeq, mul_comm M q] at htmp
        exact htmp
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    have hsubD' : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hD'dvdM hMne
      rwa [w20_betaA_supp hβ hpmax hModd hM0] at h
    have hD'ne1 : D' ≠ 1 := by
      have hq61 : q ≤ 61 := by
        have h2 := hqmem
        simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      intro h1
      rw [h1, mul_one] at hDeq
      omega
    by_cases g3 : (3 : ℕ) ∈ D'.primeFactors <;> by_cases g7 : (7 : ℕ) ∈ D'.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D'.primeFactors <;> by_cases g13 : (13 : ℕ) ∈ D'.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D'.primeFactors
    · have hSeq : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g11
          · exact g13
          · exact g17
      by_cases hb3 : D.factorization 3 ≤ 1
      · simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact w20gapA_qd_PV_b1_q5 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q19 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q23 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q29 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q31 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q37 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q41 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q43 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q47 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q53 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q59 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b1_q61 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
      · simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact w20gapA_qd_PV_b2_q5 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q19 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q23 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q29 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q31 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q37 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q41 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q43 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q47 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q53 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q59 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapA_qd_PV_b2_q61 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
    · have hSeq : D'.primeFactors = ({3, 7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g11
          · exact g13
      exact w20gapA_qd_25 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g11
          · exact g17
      exact w20gapA_qd_26 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g11
      exact w20gapA_qd_15 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g13
          · exact g17
      exact w20gapA_qd_27 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g11
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g13
      exact w20gapA_qd_16 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g11
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g7
          · exact g17
      exact w20gapA_qd_17 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g11
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g7
      exact w20gapA_qd_5 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g13
          · exact g17
      exact w20gapA_qd_28 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · simp
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g13
      exact w20gapA_qd_18 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · simp
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g17
      exact w20gapA_qd_19 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · simp
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g11
      exact w20gapA_qd_6 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · exact absurd hp g11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g13
          · exact g17
      exact w20gapA_qd_20 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · exact absurd hp g11
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g13
      exact w20gapA_qd_7 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · exact absurd hp g11
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g17
      exact w20gapA_qd_8 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g7
          · exact absurd hp g11
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl
          · exact g3
      exact w20gapA_qd_0 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g7
          · exact g11
          · exact g13
          · exact g17
      exact w20gapA_qd_29 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g7
          · exact g11
          · exact g13
      exact w20gapA_qd_21 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g7
          · exact g11
          · exact g17
      exact w20gapA_qd_22 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl
          · exact g7
          · exact g11
      exact w20gapA_qd_9 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g7
          · exact g13
          · exact g17
      exact w20gapA_qd_23 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g11
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl
          · exact g7
          · exact g13
      exact w20gapA_qd_10 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g11
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g7
          · exact g17
      exact w20gapA_qd_11 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g11
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl
          · exact g7
      exact w20gapA_qd_1 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g11
          · exact g13
          · exact g17
      exact w20gapA_qd_24 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · simp
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl | rfl
          · exact g11
          · exact g13
      exact w20gapA_qd_12 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · simp
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g11
          · exact g17
      exact w20gapA_qd_13 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · simp
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl
          · exact g11
      exact w20gapA_qd_2 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · exact absurd hp g11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g13
          · exact g17
      exact w20gapA_qd_14 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · exact absurd hp g11
          · simp
          · exact absurd hp g17
        · intro hp
          rcases hp with rfl
          · exact g13
      exact w20gapA_qd_3 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · exact absurd hp g11
          · exact absurd hp g13
          · simp
        · intro hp
          rcases hp with rfl
          · exact g17
      exact w20gapA_qd_4 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · exact absurd hp g11
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          simp at hp
      exfalso
      obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hD'ne1
      have hpmem : p ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hD'0⟩
      rw [hSeq] at hpmem
      simp at hpmem
  · have hDM : D ∣ M := by
      have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
      exact hcop.dvd_of_dvd_mul_right hDdvdMq
    have hsubD : D.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hDM hMne
      rwa [w20_betaA_supp hβ hpmax hModd hM0] at h
    have hcard : 2 ≤ D.primeFactors.card := by
      by_contra hc
      have hc1 : D.primeFactors.card ≤ 1 := by omega
      have hne1 : D ≠ 1 := by intro h; omega
      obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hpmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hDne⟩
      have hcard1 : D.primeFactors.card = 1 := by
        have hge : 1 ≤ D.primeFactors.card := Finset.card_pos.mpr ⟨p, hpmem⟩
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have haprime : a.Prime := Nat.prime_of_mem_primeFactors (by rw [ha]; exact Finset.mem_singleton_self _)
      have hcof1 : w8Cofactor D a = 1 := w20_cofactor_singleton hDne ha haprime.pos
      have hle := hres a haprime (Nat.mem_primeFactors.mp (by rw [ha]; exact Finset.mem_singleton_self _)).2.1
      rw [hcof1] at hle
      have h2 := haprime.two_le
      omega
    by_cases h3 : (3 : ℕ) ∈ D.primeFactors <;> by_cases h7 : (7 : ℕ) ∈ D.primeFactors <;> by_cases h11 : (11 : ℕ) ∈ D.primeFactors <;> by_cases h13 : (13 : ℕ) ∈ D.primeFactors <;> by_cases h17 : (17 : ℕ) ∈ D.primeFactors
    · have hSeq : D.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h11
          · exact h13
          · exact h17
      exact w20gapA_nq_25 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h11
          · exact h13
      exact w20gapA_nq_20 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h11
          · exact h17
      exact w20gapA_nq_21 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h11
      exact w20gapA_nq_10 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h13
          · exact h17
      exact w20gapA_nq_22 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h11
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h13
      exact w20gapA_nq_11 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h11
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h7
          · exact h17
      exact w20gapA_nq_12 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h11
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h7
      exact w20gapA_nq_0 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h13
          · exact h17
      exact w20gapA_nq_23 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · simp
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h13
      exact w20gapA_nq_13 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · simp
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h17
      exact w20gapA_nq_14 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · simp
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h11
      exact w20gapA_nq_1 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · exact absurd hp h11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h13
          · exact h17
      exact w20gapA_nq_15 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · exact absurd hp h11
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h13
      exact w20gapA_nq_2 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · exact absurd hp h11
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h17
      exact w20gapA_nq_3 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h7
          · exact absurd hp h11
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl
          · exact h3
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h7
          · exact h11
          · exact h13
          · exact h17
      exact w20gapA_nq_24 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h7
          · exact h11
          · exact h13
      exact w20gapA_nq_16 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h7
          · exact h11
          · exact h17
      exact w20gapA_nq_17 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl
          · exact h7
          · exact h11
      exact w20gapA_nq_4 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h7
          · exact h13
          · exact h17
      exact w20gapA_nq_18 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h11
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl
          · exact h7
          · exact h13
      exact w20gapA_nq_5 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h11
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h7
          · exact h17
      exact w20gapA_nq_6 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h11
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl
          · exact h7
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h11
          · exact h13
          · exact h17
      exact w20gapA_nq_19 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · simp
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl | rfl
          · exact h11
          · exact h13
      exact w20gapA_nq_7 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · simp
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h11
          · exact h17
      exact w20gapA_nq_8 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · simp
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl
          · exact h11
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · exact absurd hp h11
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h13
          · exact h17
      exact w20gapA_nq_9 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · exact absurd hp h11
          · simp
          · exact absurd hp h17
        · intro hp
          rcases hp with rfl
          · exact h13
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · exact absurd hp h11
          · exact absurd hp h13
          · simp
        · intro hp
          rcases hp with rfl
          · exact h17
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h7
          · exact absurd hp h11
          · exact absurd hp h13
          · exact absurd hp h17
        · intro hp
          simp at hp
      exfalso
      rw [hSeq] at hcard
      simp at hcard

theorem w20StepGapB : ∀ M q : ℕ, w606Adm M q → w606PmaxLE23 M → w8BetaB M →
    ∀ D ∈ (M * q).properDivisors, 100000000 < D → w8ResidualCase D → sigma D + 2 ≤ 2 * D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + Real.sqrt (41 * (D : ℝ) / 30) ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  intro M q hadm hpmax hβ D hDmem hgt hres hσ2
  have hadm2 := hadm
  obtain ⟨hq, hqnM, hqodd, hM0, hModd, hdef, hIlow, hIhi⟩ := hadm2
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDdvdMq : D ∣ M * q := (Nat.mem_properDivisors.mp hDmem).1
  have hqmem : q ∈ w12QsB := w20_q_mem_betaB hadm hpmax hβ
  by_cases hqD : q ∣ D
  · obtain ⟨D', hDeq⟩ := hqD
    have hD'0 : D' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDeq
      exact hDne hDeq
    have hD'dvdM : D' ∣ M := by
      have h1 : q * D' ∣ q * M := by
        have htmp := hDdvdMq
        rw [hDeq, mul_comm M q] at htmp
        exact htmp
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hD'dvdM hMne
      rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
    have hD'ne1 : D' ≠ 1 := by
      have hq61 : q ≤ 61 := by
        have h2 := hqmem
        simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> norm_num
      intro h1
      rw [h1, mul_one] at hDeq
      omega
    by_cases g3 : (3 : ℕ) ∈ D'.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D'.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D'.primeFactors <;> by_cases g19 : (19 : ℕ) ∈ D'.primeFactors <;> by_cases g23 : (23 : ℕ) ∈ D'.primeFactors
    · have hSeq : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g17
          · exact g19
          · exact g23
      by_cases hb3 : D.factorization 3 ≤ 1
      · simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl
        · exact w20gapB_qd_PV_b1_q5 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapB_qd_PV_b1_q7 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapB_qd_PV_b1_q13 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapB_qd_PV_b1_q29 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
      · simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl
        · exact w20gapB_qd_PV_b2_q5 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapB_qd_PV_b2_q7 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapB_qd_PV_b2_q13 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w20gapB_qd_PV_b2_q29 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
    · have hSeq : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g17
          · exact g19
      exact w20gapB_qd_25 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g17
          · exact g23
      exact w20gapB_qd_26 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g17
      exact w20gapB_qd_15 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g19
          · exact g23
      exact w20gapB_qd_27 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g17
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g19
      exact w20gapB_qd_16 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g17
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g11
          · exact g23
      exact w20gapB_qd_17 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp g17
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g11
      exact w20gapB_qd_5 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g3
          · exact g17
          · exact g19
          · exact g23
      exact w20gapB_qd_28 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · simp
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g17
          · exact g19
      exact w20gapB_qd_18 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · simp
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g17
          · exact g23
      exact w20gapB_qd_19 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · simp
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g17
      exact w20gapB_qd_6 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · exact absurd hp g17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g3
          · exact g19
          · exact g23
      exact w20gapB_qd_20 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · exact absurd hp g17
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g19
      exact w20gapB_qd_7 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · exact absurd hp g17
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g3
          · exact g23
      exact w20gapB_qd_8 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp g11
          · exact absurd hp g17
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl
          · exact g3
      exact w20gapB_qd_0 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact g11
          · exact g17
          · exact g19
          · exact g23
      exact w20gapB_qd_29 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g11
          · exact g17
          · exact g19
      exact w20gapB_qd_21 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g11
          · exact g17
          · exact g23
      exact w20gapB_qd_22 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · simp
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl
          · exact g11
          · exact g17
      exact w20gapB_qd_9 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g11
          · exact g19
          · exact g23
      exact w20gapB_qd_23 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g17
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl
          · exact g11
          · exact g19
      exact w20gapB_qd_10 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g17
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g11
          · exact g23
      exact w20gapB_qd_11 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · simp
          · exact absurd hp g17
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl
          · exact g11
      exact w20gapB_qd_1 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact g17
          · exact g19
          · exact g23
      exact w20gapB_qd_24 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · simp
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl | rfl
          · exact g17
          · exact g19
      exact w20gapB_qd_12 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · simp
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g17
          · exact g23
      exact w20gapB_qd_13 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · simp
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl
          · exact g17
      exact w20gapB_qd_2 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · exact absurd hp g17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact g19
          · exact g23
      exact w20gapB_qd_14 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · exact absurd hp g17
          · simp
          · exact absurd hp g23
        · intro hp
          rcases hp with rfl
          · exact g19
      exact w20gapB_qd_3 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = ({23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · exact absurd hp g17
          · exact absurd hp g19
          · simp
        · intro hp
          rcases hp with rfl
          · exact g23
      exact w20gapB_qd_4 hadm hpmax hβ hDmem hgt hres hσ2 hDeq hSeq hqmem
    · have hSeq : D'.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD' hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · exact absurd hp g17
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          simp at hp
      exfalso
      obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hD'ne1
      have hpmem : p ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hD'0⟩
      rw [hSeq] at hpmem
      simp at hpmem
  · have hDM : D ∣ M := by
      have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
      exact hcop.dvd_of_dvd_mul_right hDdvdMq
    have hsubD : D.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hDM hMne
      rwa [w20_betaB_supp hβ hpmax hModd hM0] at h
    have hcard : 2 ≤ D.primeFactors.card := by
      by_contra hc
      have hc1 : D.primeFactors.card ≤ 1 := by omega
      have hne1 : D ≠ 1 := by intro h; omega
      obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hpmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hDne⟩
      have hcard1 : D.primeFactors.card = 1 := by
        have hge : 1 ≤ D.primeFactors.card := Finset.card_pos.mpr ⟨p, hpmem⟩
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have haprime : a.Prime := Nat.prime_of_mem_primeFactors (by rw [ha]; exact Finset.mem_singleton_self _)
      have hcof1 : w8Cofactor D a = 1 := w20_cofactor_singleton hDne ha haprime.pos
      have hle := hres a haprime (Nat.mem_primeFactors.mp (by rw [ha]; exact Finset.mem_singleton_self _)).2.1
      rw [hcof1] at hle
      have h2 := haprime.two_le
      omega
    by_cases h3 : (3 : ℕ) ∈ D.primeFactors <;> by_cases h11 : (11 : ℕ) ∈ D.primeFactors <;> by_cases h17 : (17 : ℕ) ∈ D.primeFactors <;> by_cases h19 : (19 : ℕ) ∈ D.primeFactors <;> by_cases h23 : (23 : ℕ) ∈ D.primeFactors
    · have hSeq : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h17
          · exact h19
          · exact h23
      exact w20gapB_nq_25 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h17
          · exact h19
      exact w20gapB_nq_20 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h17
          · exact h23
      exact w20gapB_nq_21 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h17
      exact w20gapB_nq_10 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h19
          · exact h23
      exact w20gapB_nq_22 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h17
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h19
      exact w20gapB_nq_11 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h17
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h11
          · exact h23
      exact w20gapB_nq_12 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp h17
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h11
      exact w20gapB_nq_0 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h3
          · exact h17
          · exact h19
          · exact h23
      exact w20gapB_nq_23 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · simp
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h17
          · exact h19
      exact w20gapB_nq_13 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · simp
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h17
          · exact h23
      exact w20gapB_nq_14 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · simp
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h17
      exact w20gapB_nq_1 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · exact absurd hp h17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact h19
          · exact h23
      exact w20gapB_nq_15 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · exact absurd hp h17
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h19
      exact w20gapB_nq_2 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · exact absurd hp h17
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h3
          · exact h23
      exact w20gapB_nq_3 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hp h11
          · exact absurd hp h17
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl
          · exact h3
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact h11
          · exact h17
          · exact h19
          · exact h23
      exact w20gapB_nq_24 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h11
          · exact h17
          · exact h19
      exact w20gapB_nq_16 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h11
          · exact h17
          · exact h23
      exact w20gapB_nq_17 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · simp
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl
          · exact h11
          · exact h17
      exact w20gapB_nq_4 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h11
          · exact h19
          · exact h23
      exact w20gapB_nq_18 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h17
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl
          · exact h11
          · exact h19
      exact w20gapB_nq_5 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h17
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h11
          · exact h23
      exact w20gapB_nq_6 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · simp
          · exact absurd hp h17
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl
          · exact h11
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · simp
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl | rfl
          · exact h17
          · exact h19
          · exact h23
      exact w20gapB_nq_19 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · simp
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl | rfl
          · exact h17
          · exact h19
      exact w20gapB_nq_7 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · simp
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h17
          · exact h23
      exact w20gapB_nq_8 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · simp
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl
          · exact h17
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · exact absurd hp h17
          · simp
          · simp
        · intro hp
          rcases hp with rfl | rfl
          · exact h19
          · exact h23
      exact w20gapB_nq_9 hadm hpmax hβ hDmem hgt hres hσ2 hqmem hqD hSeq
    · have hSeq : D.primeFactors = ({19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · exact absurd hp h17
          · simp
          · exact absurd hp h23
        · intro hp
          rcases hp with rfl
          · exact h19
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = ({23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · exact absurd hp h17
          · exact absurd hp h19
          · simp
        · intro hp
          rcases hp with rfl
          · exact h23
      exfalso
      rw [hSeq] at hcard
      simp at hcard
    · have hSeq : D.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsubD hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp h3
          · exact absurd hp h11
          · exact absurd hp h17
          · exact absurd hp h19
          · exact absurd hp h23
        · intro hp
          simp at hp
      exfalso
      rw [hSeq] at hcard
      simp at hcard

theorem w20StepGap : w18StepGap := ⟨w20StepGapA, w20StepGapB⟩

/-- Headline modulo exactly: `w18ExactSumCore`, `w16MidCheckerA`, `w16MidCheckerB`,
`w18Delta1QD`, `w17DeltaWindowQ`. -/
theorem w20_w8FitExc (hliftcore : w18ExactSumCore) (hmidA : w16MidCheckerA)
    (hmidB : w16MidCheckerB) (hdelta1q : w18Delta1QD) (hwindowQ : w17DeltaWindowQ) :
    w8FitExc :=
  w18_w8FitExc_of_gap hliftcore hmidA hmidB w20StepGap hdelta1q hwindowQ

end Erdos470
