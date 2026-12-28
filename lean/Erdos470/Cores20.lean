import Erdos470.Cores0
import Erdos470.Cores1
import Erdos470.Cores2
import Erdos470.Cores3
import Erdos470.Cores4
import Erdos470.Cores5
import Erdos470.Cores6
import Erdos470.Cores7
import Erdos470.Cores8
import Erdos470.Cores9
import Erdos470.Cores10
import Erdos470.Cores11
import Erdos470.Cores12_1
import Erdos470.Cores13
import Erdos470.Cores14
import Erdos470.Cores15
import Erdos470.Cores16
import Erdos470.Cores17
import Erdos470.Cores18
import Erdos470.Cores19_1
import Erdos470.Cores19_2
import Erdos470.Cores19_3
import Erdos470.Cores19_4
import Erdos470.Cores19_5
import Erdos470.Cores19_6
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19StepGapA : ∀ M q : ℕ, q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
    w606PmaxLE23 M → w8BetaA M → q ∈ w12QsA →
    ∀ D : ℕ, D ∣ M * q → D < M * q → 276 < D → w8ResidualCase D → sigma D + 2 ≤ 2 * D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  intro M q hq hqnM hqodd hM0 hModd hpmax hβ hqmem D hDdvdMq hDlt hgt hres hσ2
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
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
        · exact w19gapA_qd_PV_b1_q5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q19 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q23 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q29 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q31 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q37 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q41 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q43 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q47 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q53 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q59 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b1_q61 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
      · simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact w19gapA_qd_PV_b2_q5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q19 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q23 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q29 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q31 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q37 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q41 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q43 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q47 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q53 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q59 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapA_qd_PV_b2_q61 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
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
      exact w19gapA_qd_25 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_26 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_15 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_27 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_16 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_17 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_28 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_18 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_19 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_6 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_20 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_7 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_8 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_0 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_29 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_21 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_22 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_9 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_23 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_10 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_11 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_1 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_24 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_12 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_13 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_2 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_14 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_3 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_qd_4 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapA_nq_25 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_20 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_21 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_10 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_22 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_11 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_12 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_0 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_23 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_13 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_14 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_1 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_15 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_2 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_3 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_24 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_16 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_17 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_4 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_18 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_6 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_19 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_7 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_8 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapA_nq_9 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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

theorem w19StepGapB : ∀ M q : ℕ, q.Prime → ¬ q ∣ M → Odd q → 0 < M → Odd M →
    w606PmaxLE23 M → w8BetaB M → q ∈ w12QsB →
    ∀ D : ℕ, D ∣ M * q → D < M * q → 276 < D → w8ResidualCase D → sigma D + 2 ≤ 2 * D →
      (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
        (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  intro M q hq hqnM hqodd hM0 hModd hpmax hβ hqmem D hDdvdMq hDlt hgt hres hσ2
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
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
        · exact w19gapB_qd_PV_b1_q5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapB_qd_PV_b1_q7 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapB_qd_PV_b1_q13 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapB_qd_PV_b1_q29 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
      · simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
        rcases hqmem with rfl | rfl | rfl | rfl
        · exact w19gapB_qd_PV_b2_q5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapB_qd_PV_b2_q7 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapB_qd_PV_b2_q13 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
        · exact w19gapB_qd_PV_b2_q29 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq (by decide) hb3 rfl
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
      exact w19gapB_qd_25 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_26 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_15 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_27 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_16 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_17 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_28 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_18 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_19 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_6 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_20 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_7 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_8 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_0 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_29 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_21 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_22 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_9 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_23 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_10 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_11 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_1 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_24 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_12 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_13 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_2 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_14 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_3 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_qd_4 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hDeq hSeq hqmem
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
      exact w19gapB_nq_25 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_20 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_21 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_10 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_22 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_11 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_12 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_0 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_23 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_13 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_14 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_1 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_15 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_2 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_3 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_24 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_16 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_17 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_4 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_18 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_5 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_6 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_19 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_7 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_8 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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
      exact w19gapB_nq_9 hq hqnM hqodd hM0 hModd hpmax hβ hDdvdMq hDlt hgt hres hσ2 hqmem hqD hSeq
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




/-!
# Wave19_03 WINDOW generic lemmas (tuple window cores, βa/βb)

Routes (wave18_14 §3.3 / wave18_19_windowgrid_math, B1-final):
* `q∤D`: sentinel vacuity (`w19_window_false_of_not_dvd`).
* `q∣D` with a missing prime `r∈PV∖suppD'`: excess-at-`r`
  (`w19_window_slack_of_missing`, via `w20_Psi_ge_excess` h0:713 +
  `w20_sum_inv_le`/`w20_sum_inv_split` h0:251/:1060; the rational
  B-value `Fprodκ−Cross2 ≤ Bnd` and margin are per-shape certs).
* `q∣D`, full support: excess prime `p*` (exists iff `D'<Mc`, i.e.
  `D<Mc·q`) via `w19_exists_lt_of_lt` + explicit cofactor divisor.
* One βa shape (`suppD'={3,7,11,13}, q=5`) where B>2: vacuity by the
  `L=1` threshold (`w19_window_false_of_t0` + `w20_prod_f_le_I` h0:217).
-/


open Finset

theorem w19_q_boundsA {q : ℕ} (h : q ∈ w12QsA) : 5 ≤ q ∧ q ≤ 61 := by
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num⟩

theorem w19_q_boundsB {q : ℕ} (h : q ∈ w12QsB) : 5 ≤ q ∧ q ≤ 29 := by
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

/-- Excess at `p` whenever `v_p(D) < v_p(N)` (specialization of
`w20_Psi_ge_excess`, StepCost53h0:713, with `E = w8Cofactor D p`). -/
theorem w19_excess_at_of_lt {N D p : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hD : D ≠ 0)
    (hDN : D ∣ N) (hlt : D.factorization p < N.factorization p) :
    (sigma D : ℚ) + (p : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D p).divisors.filter (fun e => p ≤ e), (1 : ℚ) / (e : ℚ)) ≤
      (Psi N (D + 1) : ℚ) := by
  have hED : w8Cofactor D p * p ^ D.factorization p = D := by
    unfold w8Cofactor
    exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
  have hEne : w8Cofactor D p ≠ 0 := by
    intro h0
    rw [h0] at hED
    simp at hED
    exact hD hED.symm
  have hDE : D = p ^ D.factorization p * w8Cofactor D p := by
    rw [mul_comm] at hED
    exact hED.symm
  have hpE : ¬ p ∣ w8Cofactor D p := by
    intro hdvd
    have hpos : 0 < (w8Cofactor D p).factorization p :=
      hp.factorization_pos_of_dvd hEne hdvd
    rw [w20_exp_cofactor_self hp hD] at hpos
    omega
  have hbound : ∀ r : ℕ, (p ^ (D.factorization p + 1) * w8Cofactor D p).factorization r ≤
      N.factorization r := by
    intro r
    have hEne' : (p ^ (D.factorization p + 1) * w8Cofactor D p) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) hEne
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hEne,
      Nat.factorization_pow, hp.factorization, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases hrp : r = p
    · subst hrp
      simp only [smul_eq_mul, w20_exp_cofactor_self hp hD]
      split_ifs <;> omega
    · have hif : ¬ p = r := fun h => hrp h.symm
      simp only [if_neg hif, smul_eq_mul, mul_zero, zero_add]
      rw [w20_exp_cofactor_ne hp hD hrp]
      exact (Nat.factorization_le_iff_dvd hD hN).mpr hDN r
  exact w20_Psi_ge_excess hp hN hD hEne hDN hDE hpE hbound

/-- κ-capping hypothesis for `w20_sum_inv_le` with `C = {q}`: divisors
`e < r` of `D` have `e.factorization p ≤ w20Kappa r {q} p` whenever
`v_q(D) ≤ 1`. -/
theorem w19_kappa_hyp {D q r : ℕ} (hq : q.Prime) (hD0 : 0 < D)
    (hvq : D.factorization q ≤ 1) :
    ∀ p ∈ D.primeFactors, ∀ e ∈ D.divisors, e < r →
      e.factorization p ≤ w20Kappa r {q} p := by
  intro p hpS e heD her
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0
  by_cases hpq : p = q
  · rw [hpq]
    have hle1 : e.factorization q ≤ 1 :=
      le_trans ((Nat.factorization_le_iff_dvd (by omega : e ≠ 0) (by omega : D ≠ 0)).mpr
        (Nat.mem_divisors.mp heD).1 q) hvq
    by_cases hqr : q < r
    · have hlog1 : 1 ≤ Nat.log q (r - 1) :=
        (Nat.le_log_iff_pow_le hq.one_lt (show r - 1 ≠ 0 by omega)).mpr
          (by rw [pow_one]; omega)
      unfold w20Kappa
      rw [if_pos (by simp)]
      omega
    · have hqr' : r ≤ q := by omega
      have hv0 : e.factorization q = 0 := by
        by_contra hne
        have hpos : 0 < e.factorization q := Nat.pos_of_ne_zero hne
        have hdvd : q ^ e.factorization q ∣ e := Nat.ordProj_dvd e q
        have hle : q ^ e.factorization q ≤ e := Nat.le_of_dvd hepos hdvd
        have hqle : q ≤ q ^ e.factorization q :=
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e.factorization q :=
                Nat.pow_le_pow_right hq.pos hpos
        omega
      rw [hv0]
      exact Nat.zero_le _
  · unfold w20Kappa
    rw [if_neg (by simp [hpq])]
    exact w20_exp_le_log hpp hepos her

/-- Slack from a Ψ bound: `σ(D)+K ≤ Ψ'_N(D+1)` and `2D ≤ σ(D)` give
`slack ≥ K+24`. -/
theorem w19_slack_ge_of_psi_ge {N D K : ℕ} (h : sigma D + K ≤ Psi N (D + 1))
    (hσge : 2 * D ≤ sigma D) : ((K : ℤ) + 24) ≤ slack N D := by
  have hZ : ((sigma D + K : ℕ) : ℤ) ≤ ((Psi N (D + 1) : ℕ) : ℤ) := by exact_mod_cast h
  have hZ2 : ((2 * D : ℕ) : ℤ) ≤ ((sigma D : ℕ) : ℤ) := by exact_mod_cast hσge
  unfold slack
  push_cast at hZ hZ2 ⊢
  linarith [hZ, hZ2]

theorem w19_I_ge_two_of_sigma_ge {D : ℕ} (hD0 : 0 < D) (hσ : 2 * D ≤ sigma D) :
    (2 : ℚ) ≤ I D := by
  have h1 := w20_sigma_eq hD0
  have h2 : (2 : ℚ) * (D : ℚ) ≤ (sigma D : ℚ) := by
    have h3 : ((2 * D : ℕ) : ℚ) ≤ ((sigma D : ℕ) : ℚ) := by exact_mod_cast hσ
    push_cast at h3
    exact h3
  rw [h1] at h2
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD0
  have h2' : (2 : ℚ) * (D : ℚ) ≤ (I D) * (D : ℚ) := by
    rw [mul_comm (I D) (D : ℚ)]
    exact h2
  by_contra hlt
  push_neg at hlt
  have hlt2 := mul_lt_mul_of_pos_right hlt hDpos
  linarith [h2', hlt2]

/-- Window `q∤D` vacuity by sentinel bound `I M ≤ S < 2`. -/
theorem w19_window_false_of_not_dvd {M q D : ℕ} {S : ℚ} (hq : q.Prime) (hM0 : M ≠ 0)
    (hD0 : 0 < D) (hsent : I M ≤ S) (hS : S < 2) (hDdvd : D ∣ M * q)
    (hqD : ¬ q ∣ D) (hσge : 2 * D ≤ sigma D) : False := by
  have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ M := hcop.dvd_of_dvd_mul_right hDdvd
  have hID : I D ≤ S := le_trans (w17_I_le_of_dvd hM0 (by omega) hDM) hsent
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hσge
  linarith [hID, hI2, hS]

/-- Window `q∣D` via a missing prime `r`: excess-at-`r` ≥ K. -/
theorem w19_window_slack_of_missing {Mc q D D' r : ℕ} {SD : Finset ℕ} {Bnd : ℚ}
    {Dmin K : ℕ}
    (hq : q.Prime) (hqnM : ¬ q ∣ Mc) (hMc0 : Mc ≠ 0)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ Mc) (hDdvd : D ∣ Mc * q)
    (hr : r.Prime) (hrMc : 1 ≤ Mc.factorization r) (hrD' : r ∉ D'.primeFactors)
    (hrq : r ≠ q)
    (hsuppD : D.primeFactors = SD)
    (hB : w20Fprod SD (w20Kappa r {q}) - w20Cross2 SD r ≤ Bnd)
    (hB2 : (0 : ℚ) ≤ 2 - Bnd)
    (hI2 : (2 : ℚ) ≤ I D)
    (hDmin : Dmin ≤ D)
    (hmargin : (K : ℚ) ≤ (r : ℚ) * (Dmin : ℚ) * (2 - Bnd))
    (hσge : 2 * D ≤ sigma D) :
    ((K : ℤ) + 24) ≤ slack (Mc * q) D := by
  have hD0 : 0 < D := by
    rw [hDeq]
    exact Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hD'0)
  have hDne : D ≠ 0 := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqnM (dvd_trans h hD'dvdMc)
  have hvq : D.factorization q ≤ 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hvr : D.factorization r = 0 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    have hif : ¬ q = r := fun h => hrq h.symm
    rw [if_neg hif, zero_add]
    exact w20_exp_eq_zero_of_not_dvd hr
      (fun h => hrD' (Nat.mem_primeFactors.mpr ⟨hr, h, hD'0⟩))
  have hcof : w8Cofactor D r = D := by
    unfold w8Cofactor
    rw [hvr]
    simp
  have hlt : D.factorization r < (Mc * q).factorization r := by
    rw [hvr, Nat.factorization_mul hMc0 hq.ne_zero, Finsupp.add_apply]
    have hqf : q.factorization r = 0 := by
      rw [hq.factorization, Finsupp.single_apply]
      simp [Ne.symm hrq]
    rw [hqf, add_zero]
    omega
  have hexc := w19_excess_at_of_lt hr (mul_ne_zero hMc0 hq.ne_zero) hDne hDdvd hlt
  rw [hcof] at hexc
  have hr1 : 1 < r := hr.one_lt
  have hκhyp := w19_kappa_hyp (q := q) (r := r) hq hD0 hvq
  have hsumle : (∑ e ∈ D.divisors.filter (fun e => e < r), (1 : ℚ) / (e : ℚ)) ≤ Bnd := by
    have h1 := w20_sum_inv_le hDne hr1 hκhyp
    rw [hsuppD] at h1
    exact le_trans h1 hB
  have hsplit := w20_sum_inv_split hD0 r
  have hge : (∑ e ∈ D.divisors.filter (fun e => r ≤ e), (1 : ℚ) / (e : ℚ)) ≥ 2 - Bnd := by
    linarith [hsplit, hsumle, hI2]
  have hmul : (r : ℚ) * (Dmin : ℚ) * (2 - Bnd) ≤
      (r : ℚ) * (D : ℚ) * (∑ e ∈ D.divisors.filter (fun e => r ≤ e), (1 : ℚ) / (e : ℚ)) := by
    have hnn : (0 : ℚ) ≤ (r : ℚ) * (Dmin : ℚ) := by positivity
    have hnn2 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hDcast : (Dmin : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDmin
    calc (r : ℚ) * (Dmin : ℚ) * (2 - Bnd) ≤ (r : ℚ) * (Dmin : ℚ) *
            (∑ e ∈ D.divisors.filter (fun e => r ≤ e), (1 : ℚ) / (e : ℚ)) :=
          mul_le_mul_of_nonneg_left hge hnn
      _ ≤ (r : ℚ) * (D : ℚ) *
            (∑ e ∈ D.divisors.filter (fun e => r ≤ e), (1 : ℚ) / (e : ℚ)) := by
          have hnn3 : (0 : ℚ) ≤
              (∑ e ∈ D.divisors.filter (fun e => r ≤ e), (1 : ℚ) / (e : ℚ)) := by
            apply Finset.sum_nonneg
            intro e _
            positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDcast hnn2) hnn3
  have hPsiK : (sigma D : ℚ) + (K : ℚ) ≤ (Psi (Mc * q) (D + 1) : ℚ) := by
    linarith [hexc, hmargin, hmul]
  have hPsiN : sigma D + K ≤ Psi (Mc * q) (D + 1) := by
    have h2 : ((sigma D + K : ℕ) : ℚ) ≤ ((Psi (Mc * q) (D + 1) : ℕ) : ℚ) := by
      push_cast
      push_cast at hPsiK
      exact hPsiK
    exact_mod_cast h2
  exact w19_slack_ge_of_psi_ge hPsiN hσge

/-- Existence of an excess prime at full support: `D' < Mc` with both
supports `= PV` gives `p* ∈ PV` with `v_{p*}(D') < v_{p*}(Mc)`. -/
theorem w19_exists_lt_of_lt {Mc D' : ℕ} {PV : Finset ℕ}
    (hD'dvdMc : D' ∣ Mc) (hMc0 : Mc ≠ 0) (hD'0 : D' ≠ 0)
    (hsuppMc : Mc.primeFactors = PV) (hsuppD' : D'.primeFactors = PV)
    (hlt : D' < Mc) : ∃ p ∈ PV, D'.factorization p < Mc.factorization p := by
  by_contra hcon
  push_neg at hcon
  have heq : Mc = D' := by
    apply Nat.eq_of_factorization_eq hMc0 hD'0
    intro p
    by_cases hpPV : p ∈ PV
    · have hle1 : D'.factorization p ≤ Mc.factorization p :=
        (Nat.factorization_le_iff_dvd hD'0 hMc0).mpr hD'dvdMc p
      have hle2 : Mc.factorization p ≤ D'.factorization p := hcon p hpPV
      omega
    · have h1 : Mc.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ Mc.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        rw [hsuppMc] at hmem
        exact hpPV hmem
      have h2 : D'.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ D'.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        rw [hsuppD'] at hmem
        exact hpPV hmem
      rw [h1, h2]
  omega

/-- A product of two primes `a·b` (both ≠ `p`, both dividing `D` to
exponent ≥ 1) divides the cofactor `w8Cofactor D p`. -/
theorem w19_dvd_cofactor_of_dvd_mul {D p a b : ℕ} (hp : p.Prime) (hD : D ≠ 0)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p)
    (haD : 1 ≤ D.factorization a) (hbD : 1 ≤ D.factorization b) :
    a * b ∣ w8Cofactor D p := by
  have hED : w8Cofactor D p * p ^ D.factorization p = D := by
    unfold w8Cofactor
    exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
  have hEne : w8Cofactor D p ≠ 0 := by
    intro h0
    rw [h0] at hED
    simp at hED
    exact hD hED.symm
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero ha.ne_zero hb.ne_zero) hEne, Finsupp.le_iff]
  intro s _
  have hfact : (a * b).factorization s =
      (if s = a then 1 else 0) + (if s = b then 1 else 0) := by
    rw [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply,
      ha.factorization, hb.factorization, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hsa : s = a <;> by_cases hsb : s = b <;> simp_all <;> omega
  rw [hfact]
  by_cases hsa : s = a
  · subst hsa
    rw [if_pos rfl, if_neg hab]
    simp only [add_zero]
    rw [w20_exp_cofactor_ne hp hD hap]
    exact haD
  · by_cases hsb : s = b
    · subst hsb
      rw [if_neg (fun h => hsa h), if_pos rfl]
      simp only [zero_add]
      rw [w20_exp_cofactor_ne hp hD hbp]
      exact hbD
    · rw [if_neg hsa, if_neg hsb, Nat.add_zero]
      exact Nat.zero_le _

/-- Threshold vacuity for the one window shape where `B > 2`:
`t0 ≤ I(D)` with `(t0−2)·Dmin > 52` contradicts `σ(D) ≤ 2D+52`. -/
theorem w19_window_false_of_t0 {D Dmin : ℕ} {t0 : ℚ} (hD0 : 0 < D)
    (ht0 : t0 ≤ I D) (ht2 : (2 : ℚ) ≤ t0) (hDmin : Dmin ≤ D)
    (hmarg : (52 : ℚ) < (t0 - 2) * (Dmin : ℚ))
    (hσle : sigma D ≤ 2 * D + 52) : False := by
  have h1 := w20_sigma_eq hD0
  have hσQ : (sigma D : ℚ) ≤ 2 * (D : ℚ) + 52 := by
    have h3 : ((sigma D : ℕ) : ℚ) ≤ ((2 * D + 52 : ℕ) : ℚ) := by exact_mod_cast hσle
    push_cast at h3
    exact h3
  rw [h1] at hσQ
  have hDnn : (0 : ℚ) ≤ (D : ℚ) := by positivity
  have hge : t0 * (D : ℚ) ≤ (D : ℚ) * I D := by
    have htmp := mul_le_mul_of_nonneg_right ht0 hDnn
    rwa [mul_comm (I D) (D : ℚ)] at htmp
  have hDminQ : (Dmin : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDmin
  have hmono : (t0 - 2) * (Dmin : ℚ) ≤ (t0 - 2) * (D : ℚ) :=
    mul_le_mul_of_nonneg_left hDminQ (by linarith [ht2])
  linarith [hσQ, hge, hmarg, hmono]

theorem w19_cofactor_ne {D p : ℕ} (hp : p.Prime) (hD : D ≠ 0) :
    w8Cofactor D p ≠ 0 := by
  have hED : w8Cofactor D p * p ^ D.factorization p = D := by
    unfold w8Cofactor
    exact Nat.div_mul_cancel (Nat.ordProj_dvd D p)
  intro h0
  rw [h0] at hED
  simp at hED
  exact hD hED.symm

/-- Lower bound `D ≥ max(q·∏_{suppD'} p, 277)` in the `q∣D` case. -/
theorem w19_dmin_le {q D D' : ℕ} {S : Finset ℕ} (hDeq : D = q * D') (hD'0 : D' ≠ 0)
    (hSeq : D'.primeFactors = S) (h276 : 276 < D) :
    max (q * ∏ p ∈ S, p) 277 ≤ D := by
  have h1 : (∏ p ∈ S, p) ∣ D' := hSeq ▸ Nat.prod_primeFactors_dvd D'
  have h2 : (∏ p ∈ S, p) ≤ D' := Nat.le_of_dvd (Nat.pos_of_ne_zero hD'0) h1
  have h3 : q * (∏ p ∈ S, p) ≤ q * D' := mul_le_mul_of_nonneg_left h2 (Nat.zero_le q)
  rw [hDeq] at h276 ⊢
  omega

end Erdos470
