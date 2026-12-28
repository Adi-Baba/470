import Erdos470.Cores22
import Erdos470.Cores23
import Erdos470.Cores24
import Erdos470.Cores25
import Erdos470.Cores26
import Erdos470.Cores27
import Erdos470.Cores28
import Erdos470.Cores29
import Erdos470.Cores30
import Erdos470.Cores31
import Erdos470.Cores32
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 12800000 in
theorem w19BMIDPrimeA_proved : w18BMIDPrimeA := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hσ2 _hsmall
  have hq : q.Prime := w18_prime_of_mem_QsA_f hqmem
  have hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := w18_not_dvd_tupleA_of_mem_f hqmem
  have ha1 : 1 ≤ a := w19_mem_range'_ge ha
  have hb1 : 1 ≤ b := w19_mem_range'_ge hb
  have hc1 : 1 ≤ c := w19_mem_range'_ge hc
  have hd1 : 1 ≤ d := w19_mem_range'_ge hdd
  have hD0 : 0 < D := by omega
  by_cases hqD : q ∣ D
  · obtain ⟨D', hDeq⟩ := hqD
    have hD'0 : D' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDeq
      omega
    have hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
      have h1 : q * D' ∣ q * (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
        have htmp := hDdvd
        rw [hDeq, mul_comm (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) q] at htmp
        exact htmp
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    have hsub : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hD'dvdMc (by positivity)
      rwa [w19_supp_tupleA ha1 hb1 hc1 hd1] at h
    by_cases g3 : (3 : ℕ) ∈ D'.primeFactors <;> by_cases g7 : (7 : ℕ) ∈ D'.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D'.primeFactors <;> by_cases g13 : (13 : ℕ) ∈ D'.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D'.primeFactors
    · -- supp 0
      have hSeq : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      · have hfin := w19_bmidA_qd_0_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_0_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 1
      have hSeq : D'.primeFactors = ({3, 7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_1_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_1_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 2
      have hSeq : D'.primeFactors = ({3, 7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_2_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_2_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 3
      have hSeq : D'.primeFactors = ({3, 7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_3_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_3_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 4
      have hSeq : D'.primeFactors = ({3, 7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_4_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_4_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 5
      have hSeq : D'.primeFactors = ({3, 7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_5_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_5_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 6
      have hSeq : D'.primeFactors = ({3, 7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_6_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_6_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 7
      have hSeq : D'.primeFactors = ({3, 7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_7_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_7_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 8
      have hSeq : D'.primeFactors = ({3, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_8_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_8_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 9
      have hSeq : D'.primeFactors = ({3, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_9_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_9_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 10
      have hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_10_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_10_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 11
      have hSeq : D'.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_11_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_11_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 12
      have hSeq : D'.primeFactors = ({3, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_12_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_12_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 13
      have hSeq : D'.primeFactors = ({3, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_13_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_13_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 14
      have hSeq : D'.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_qd_14_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_qd_14_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 15
      have hSeq : D'.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_15 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 16
      have hSeq : D'.primeFactors = ({7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_16 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 17
      have hSeq : D'.primeFactors = ({7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_17 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 18
      have hSeq : D'.primeFactors = ({7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_18 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 19
      have hSeq : D'.primeFactors = ({7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_19 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 20
      have hSeq : D'.primeFactors = ({7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_20 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 21
      have hSeq : D'.primeFactors = ({7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_21 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 22
      have hSeq : D'.primeFactors = ({7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_22 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 23
      have hSeq : D'.primeFactors = ({7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_23 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 24
      have hSeq : D'.primeFactors = ({11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_24 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 25
      have hSeq : D'.primeFactors = ({11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_25 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 26
      have hSeq : D'.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_26 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 27
      have hSeq : D'.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_27 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 28
      have hSeq : D'.primeFactors = ({13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_28 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 29
      have hSeq : D'.primeFactors = ({13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_29 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 30
      have hSeq : D'.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_qd_30 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 31
      have hSeq : D'.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · exact absurd hp g11
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          simp at hp
      have hfin := w19_bmidA_qd_31 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
  · have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    have hDM : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := hcopDq.dvd_of_dvd_mul_right hDdvd
    have hsub : D.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hDM (by positivity)
      rwa [w19_supp_tupleA ha1 hb1 hc1 hd1] at h
    by_cases g3 : (3 : ℕ) ∈ D.primeFactors <;> by_cases g7 : (7 : ℕ) ∈ D.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D.primeFactors <;> by_cases g13 : (13 : ℕ) ∈ D.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D.primeFactors
    · -- supp 0
      have hSeq : D.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      · have hfin := w19_bmidA_nq_0_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_0_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 1
      have hSeq : D.primeFactors = ({3, 7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_1_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_1_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 2
      have hSeq : D.primeFactors = ({3, 7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_2_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_2_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 3
      have hSeq : D.primeFactors = ({3, 7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_3_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_3_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 4
      have hSeq : D.primeFactors = ({3, 7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_4_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_4_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 5
      have hSeq : D.primeFactors = ({3, 7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_5_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_5_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 6
      have hSeq : D.primeFactors = ({3, 7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_6_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_6_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 7
      have hSeq : D.primeFactors = ({3, 7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_7 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 8
      have hSeq : D.primeFactors = ({3, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_8_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_8_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 9
      have hSeq : D.primeFactors = ({3, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_9_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_9_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 10
      have hSeq : D.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_10_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_10_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 11
      have hSeq : D.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_11 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 12
      have hSeq : D.primeFactors = ({3, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidA_nq_12_b1 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidA_nq_12_b2 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 13
      have hSeq : D.primeFactors = ({3, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_13 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 14
      have hSeq : D.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_14 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 15
      have hSeq : D.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_15 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 16
      have hSeq : D.primeFactors = ({7, 11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_16 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 17
      have hSeq : D.primeFactors = ({7, 11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_17 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 18
      have hSeq : D.primeFactors = ({7, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_18 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 19
      have hSeq : D.primeFactors = ({7, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_19 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 20
      have hSeq : D.primeFactors = ({7, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_20 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 21
      have hSeq : D.primeFactors = ({7, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_21 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 22
      have hSeq : D.primeFactors = ({7, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_22 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 23
      have hSeq : D.primeFactors = ({7} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_23 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 24
      have hSeq : D.primeFactors = ({11, 13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_24 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 25
      have hSeq : D.primeFactors = ({11, 13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_25 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 26
      have hSeq : D.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_26 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 27
      have hSeq : D.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_27 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 28
      have hSeq : D.primeFactors = ({13, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_28 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 29
      have hSeq : D.primeFactors = ({13} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_29 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 30
      have hSeq : D.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidA_nq_30 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 31
      have hSeq : D.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ) := hsub hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g7
          · exact absurd hp g11
          · exact absurd hp g13
          · exact absurd hp g17
        · intro hp
          simp at hp
      have hfin := w19_bmidA_nq_31 ha1 hb1 hc1 hd1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega




open Finset

set_option maxHeartbeats 12800000 in
theorem w19BMIDPrimeB_proved : w18BMIDPrimeB := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hσ2 _hsmall
  have hq : q.Prime := w18_prime_of_mem_QsB_f hqmem
  have hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := w18_not_dvd_tupleB_of_mem_f hqmem
  have ha3 : 3 ≤ a := w19_mem_range'_ge ha
  have hb1 : 1 ≤ b := w19_mem_range'_ge hb
  have hc1 : 1 ≤ c := w19_mem_range'_ge hc
  have hd1 : 1 ≤ d := w19_mem_range'_ge hdd
  have he1 : 1 ≤ e := w19_mem_range'_ge he
  have hD0 : 0 < D := by omega
  by_cases hqD : q ∣ D
  · obtain ⟨D', hDeq⟩ := hqD
    have hD'0 : D' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDeq
      omega
    have hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : q * D' ∣ q * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        have htmp := hDdvd
        rw [hDeq, mul_comm (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) q] at htmp
        exact htmp
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    have hsub : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hD'dvdMc (by positivity)
      rwa [w19_supp_tupleB ha3 hb1 hc1 hd1 he1] at h
    by_cases g3 : (3 : ℕ) ∈ D'.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D'.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D'.primeFactors <;> by_cases g19 : (19 : ℕ) ∈ D'.primeFactors <;> by_cases g23 : (23 : ℕ) ∈ D'.primeFactors
    · -- supp 0
      have hSeq : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      · have hfin := w19_bmidB_qd_0_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_0_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 1
      have hSeq : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_1_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_1_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 2
      have hSeq : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_2_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_2_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 3
      have hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_3_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_3_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 4
      have hSeq : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_4_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_4_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 5
      have hSeq : D'.primeFactors = ({3, 11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_5_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_5_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 6
      have hSeq : D'.primeFactors = ({3, 11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_6_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_6_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 7
      have hSeq : D'.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_7_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_7_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 8
      have hSeq : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_8_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_8_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 9
      have hSeq : D'.primeFactors = ({3, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_9_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_9_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 10
      have hSeq : D'.primeFactors = ({3, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_10_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_10_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 11
      have hSeq : D'.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_11_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_11_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 12
      have hSeq : D'.primeFactors = ({3, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_12_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_12_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 13
      have hSeq : D'.primeFactors = ({3, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_13_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_13_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 14
      have hSeq : D'.primeFactors = ({3, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_qd_14_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_qd_14_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 15
      have hSeq : D'.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_15 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 16
      have hSeq : D'.primeFactors = ({11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_16 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 17
      have hSeq : D'.primeFactors = ({11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_17 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 18
      have hSeq : D'.primeFactors = ({11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_18 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 19
      have hSeq : D'.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_19 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 20
      have hSeq : D'.primeFactors = ({11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_20 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 21
      have hSeq : D'.primeFactors = ({11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_21 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 22
      have hSeq : D'.primeFactors = ({11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_22 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 23
      have hSeq : D'.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_23 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 24
      have hSeq : D'.primeFactors = ({17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_24 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 25
      have hSeq : D'.primeFactors = ({17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_25 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 26
      have hSeq : D'.primeFactors = ({17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_26 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 27
      have hSeq : D'.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_27 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 28
      have hSeq : D'.primeFactors = ({19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_28 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 29
      have hSeq : D'.primeFactors = ({19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_29 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 30
      have hSeq : D'.primeFactors = ({23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_qd_30 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 31
      have hSeq : D'.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · exact absurd hp g17
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          simp at hp
      have hfin := w19_bmidB_qd_31 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hres hσ2 hSeq
      push_cast at hfin
      omega
  · have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
    have hsub : D.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hDM (by positivity)
      rwa [w19_supp_tupleB ha3 hb1 hc1 hd1 he1] at h
    by_cases g3 : (3 : ℕ) ∈ D.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D.primeFactors <;> by_cases g19 : (19 : ℕ) ∈ D.primeFactors <;> by_cases g23 : (23 : ℕ) ∈ D.primeFactors
    · -- supp 0
      have hSeq : D.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      · have hfin := w19_bmidB_nq_0_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_0_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 1
      have hSeq : D.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_1_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_1_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 2
      have hSeq : D.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_2_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_2_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 3
      have hSeq : D.primeFactors = ({3, 11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_3_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_3_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 4
      have hSeq : D.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_4_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_4_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 5
      have hSeq : D.primeFactors = ({3, 11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_5_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_5_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 6
      have hSeq : D.primeFactors = ({3, 11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_6_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_6_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 7
      have hSeq : D.primeFactors = ({3, 11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_7 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 8
      have hSeq : D.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_8_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_8_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 9
      have hSeq : D.primeFactors = ({3, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_9_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_9_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 10
      have hSeq : D.primeFactors = ({3, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_10_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_10_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 11
      have hSeq : D.primeFactors = ({3, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_11 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 12
      have hSeq : D.primeFactors = ({3, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      by_cases hb3 : D.factorization 3 ≤ 1
      · have hfin := w19_bmidB_nq_12_b1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
      · have hfin := w19_bmidB_nq_12_b2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq hb3
        push_cast at hfin
        omega
    · -- supp 13
      have hSeq : D.primeFactors = ({3, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_13 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 14
      have hSeq : D.primeFactors = ({3, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_14 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 15
      have hSeq : D.primeFactors = ({3} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_15 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 16
      have hSeq : D.primeFactors = ({11, 17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_16 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 17
      have hSeq : D.primeFactors = ({11, 17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_17 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 18
      have hSeq : D.primeFactors = ({11, 17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_18 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 19
      have hSeq : D.primeFactors = ({11, 17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_19 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 20
      have hSeq : D.primeFactors = ({11, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_20 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 21
      have hSeq : D.primeFactors = ({11, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_21 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 22
      have hSeq : D.primeFactors = ({11, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_22 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 23
      have hSeq : D.primeFactors = ({11} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_23 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 24
      have hSeq : D.primeFactors = ({17, 19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_24 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 25
      have hSeq : D.primeFactors = ({17, 19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_25 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 26
      have hSeq : D.primeFactors = ({17, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_26 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 27
      have hSeq : D.primeFactors = ({17} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_27 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 28
      have hSeq : D.primeFactors = ({19, 23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_28 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 29
      have hSeq : D.primeFactors = ({19} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_29 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 30
      have hSeq : D.primeFactors = ({23} : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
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
      have hfin := w19_bmidB_nq_30 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega
    · -- supp 31
      have hSeq : D.primeFactors = (∅ : Finset ℕ) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
        constructor
        · intro hp
          have hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ) := hsub hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
          rcases hpPV with rfl | rfl | rfl | rfl | rfl
          · exact absurd hp g3
          · exact absurd hp g11
          · exact absurd hp g17
          · exact absurd hp g19
          · exact absurd hp g23
        · intro hp
          simp at hp
      have hfin := w19_bmidB_nq_31 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDdvd hqD h276 hres hσ2 hSeq
      push_cast at hfin
      omega




open Finset

set_option maxHeartbeats 12800000 in
theorem w19WindowGridPrimeA_proved : w18WindowGridPrimeA := by
  intro a b c d q D ha hb hc hdd hqmem hDdvd h276 hle1e8 hDlt hres hge hle52
  have hq : q.Prime := w18_prime_of_mem_QsA_f hqmem
  have hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := w18_not_dvd_tupleA_of_mem_f hqmem
  have ha1 : 1 ≤ a := w19_mem_range'_ge ha
  have hb1 : 1 ≤ b := w19_mem_range'_ge hb
  have hc1 : 1 ≤ c := w19_mem_range'_ge hc
  have hd1 : 1 ≤ d := w19_mem_range'_ge hdd
  have hD0 : 0 < D := by omega
  by_cases hqD : q ∣ D
  · obtain ⟨D', hDeq⟩ := hqD
    have hD'0 : D' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDeq
      omega
    have hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
      have h1 : q * D' ∣ q * (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
        have htmp := hDdvd
        rw [hDeq, mul_comm (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) q] at htmp
        exact htmp
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    have hsubD' : D'.primeFactors ⊆ ({3, 7, 11, 13, 17} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hD'dvdMc (by positivity)
      rwa [w19_supp_tupleA ha1 hb1 hc1 hd1] at h
    by_cases g3 : (3 : ℕ) ∈ D'.primeFactors <;> by_cases g7 : (7 : ℕ) ∈ D'.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D'.primeFactors <;> by_cases g13 : (13 : ℕ) ∈ D'.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D'.primeFactors
    · -- supp 0
      have hSeq : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp0 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 1
      have hSeq : D'.primeFactors = ({3, 7, 11, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp1 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 2
      have hSeq : D'.primeFactors = ({3, 7, 11, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp2 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 3
      have hSeq : D'.primeFactors = ({3, 7, 11} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp3 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 4
      have hSeq : D'.primeFactors = ({3, 7, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp4 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 5
      have hSeq : D'.primeFactors = ({3, 7, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp5 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 6
      have hSeq : D'.primeFactors = ({3, 7, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp6 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 7
      have hSeq : D'.primeFactors = ({3, 7} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp7 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 8
      have hSeq : D'.primeFactors = ({3, 11, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp8 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 9
      have hSeq : D'.primeFactors = ({3, 11, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp9 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 10
      have hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp10 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 11
      have hSeq : D'.primeFactors = ({3, 11} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp11 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 12
      have hSeq : D'.primeFactors = ({3, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp12 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 13
      have hSeq : D'.primeFactors = ({3, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp13 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 14
      have hSeq : D'.primeFactors = ({3, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp14 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 15
      have hSeq : D'.primeFactors = ({3} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp15 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 16
      have hSeq : D'.primeFactors = ({7, 11, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp16 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 17
      have hSeq : D'.primeFactors = ({7, 11, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp17 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 18
      have hSeq : D'.primeFactors = ({7, 11, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp18 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 19
      have hSeq : D'.primeFactors = ({7, 11} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp19 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 20
      have hSeq : D'.primeFactors = ({7, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp20 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 21
      have hSeq : D'.primeFactors = ({7, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp21 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 22
      have hSeq : D'.primeFactors = ({7, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp22 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 23
      have hSeq : D'.primeFactors = ({7} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp23 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 24
      have hSeq : D'.primeFactors = ({11, 13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp24 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 25
      have hSeq : D'.primeFactors = ({11, 13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp25 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 26
      have hSeq : D'.primeFactors = ({11, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp26 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 27
      have hSeq : D'.primeFactors = ({11} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp27 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 28
      have hSeq : D'.primeFactors = ({13, 17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp28 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 29
      have hSeq : D'.primeFactors = ({13} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp29 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 30
      have hSeq : D'.primeFactors = ({17} : Finset ℕ) := by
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
      have hfin := w19_windowA_supp30 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
    · -- supp 31
      have hSeq : D'.primeFactors = (∅ : Finset ℕ) := by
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
      have hfin := w19_windowA_supp31 ha1 hb1 hc1 hd1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle52 hSeq
      push_cast at hfin
      omega
  · exfalso
    exact w19_window_false_of_not_dvd hq (by positivity) hD0 (w19_sentinelA_tuple ha1 hb1 hc1 hd1) (by norm_num) hDdvd hqD hge




open Finset

set_option maxHeartbeats 12800000 in
theorem w19WindowGridPrimeB_proved : w18WindowGridPrimeB := by
  intro a b c d e q D ha hb hc hdd he hqmem hDdvd h276 hle1e8 hDlt hres hge hle50
  have hq : q.Prime := w18_prime_of_mem_QsB_f hqmem
  have hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := w18_not_dvd_tupleB_of_mem_f hqmem
  have ha3 : 3 ≤ a := w19_mem_range'_ge ha
  have hb1 : 1 ≤ b := w19_mem_range'_ge hb
  have hc1 : 1 ≤ c := w19_mem_range'_ge hc
  have hd1 : 1 ≤ d := w19_mem_range'_ge hdd
  have he1 : 1 ≤ e := w19_mem_range'_ge he
  have hD0 : 0 < D := by omega
  by_cases hqD : q ∣ D
  · obtain ⟨D', hDeq⟩ := hqD
    have hD'0 : D' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDeq
      omega
    have hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
      have h1 : q * D' ∣ q * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
        have htmp := hDdvd
        rw [hDeq, mul_comm (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) q] at htmp
        exact htmp
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos h1
    have hsubD' : D'.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ) := by
      have h := Nat.primeFactors_mono hD'dvdMc (by positivity)
      rwa [w19_supp_tupleB ha3 hb1 hc1 hd1 he1] at h
    by_cases g3 : (3 : ℕ) ∈ D'.primeFactors <;> by_cases g11 : (11 : ℕ) ∈ D'.primeFactors <;> by_cases g17 : (17 : ℕ) ∈ D'.primeFactors <;> by_cases g19 : (19 : ℕ) ∈ D'.primeFactors <;> by_cases g23 : (23 : ℕ) ∈ D'.primeFactors
    · -- supp 0
      have hSeq : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp0 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 1
      have hSeq : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp1 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 2
      have hSeq : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp2 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 3
      have hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp3 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 4
      have hSeq : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp4 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 5
      have hSeq : D'.primeFactors = ({3, 11, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp5 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 6
      have hSeq : D'.primeFactors = ({3, 11, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp6 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 7
      have hSeq : D'.primeFactors = ({3, 11} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp7 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 8
      have hSeq : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp8 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 9
      have hSeq : D'.primeFactors = ({3, 17, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp9 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 10
      have hSeq : D'.primeFactors = ({3, 17, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp10 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 11
      have hSeq : D'.primeFactors = ({3, 17} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp11 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 12
      have hSeq : D'.primeFactors = ({3, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp12 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 13
      have hSeq : D'.primeFactors = ({3, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp13 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 14
      have hSeq : D'.primeFactors = ({3, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp14 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 15
      have hSeq : D'.primeFactors = ({3} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp15 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 16
      have hSeq : D'.primeFactors = ({11, 17, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp16 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 17
      have hSeq : D'.primeFactors = ({11, 17, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp17 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 18
      have hSeq : D'.primeFactors = ({11, 17, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp18 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 19
      have hSeq : D'.primeFactors = ({11, 17} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp19 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 20
      have hSeq : D'.primeFactors = ({11, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp20 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 21
      have hSeq : D'.primeFactors = ({11, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp21 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 22
      have hSeq : D'.primeFactors = ({11, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp22 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 23
      have hSeq : D'.primeFactors = ({11} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp23 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 24
      have hSeq : D'.primeFactors = ({17, 19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp24 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 25
      have hSeq : D'.primeFactors = ({17, 19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp25 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 26
      have hSeq : D'.primeFactors = ({17, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp26 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 27
      have hSeq : D'.primeFactors = ({17} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp27 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 28
      have hSeq : D'.primeFactors = ({19, 23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp28 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 29
      have hSeq : D'.primeFactors = ({19} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp29 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 30
      have hSeq : D'.primeFactors = ({23} : Finset ℕ) := by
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
      have hfin := w19_windowB_supp30 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
    · -- supp 31
      have hSeq : D'.primeFactors = (∅ : Finset ℕ) := by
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
      have hfin := w19_windowB_supp31 ha3 hb1 hc1 hd1 he1 hq hqM hqmem hDeq hD'0 hD'dvdMc hDdvd hDlt h276 hge hle50 hSeq
      push_cast at hfin
      omega
  · exfalso
    exact w19_window_false_of_not_dvd hq (by positivity) hD0 (w19_sentinelB_tuple ha3 hb1 hc1 hd1 he1) (by norm_num) hDdvd hqD hge

end Erdos470
