import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_qd_27 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({11} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((798 : ℚ) / 605) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 11 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((798 : ℚ) / 605) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 15972 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({11} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 11 then 2 else 1) p) = 605 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 15972 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 2 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 2 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 15972 = (12 * 11) * 11 ^ 2 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 7 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 13 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 13 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 17 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 21 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 21 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 39 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 39 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 55) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(5, 11)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 91 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 91 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa 119 ({5} : Finset ℕ)) = ((72 : ℚ) / 55) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 5 ({11} : Finset ℕ)) 119 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({11} : Finset ℕ))) ×ˢ ((insert 5 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((798 : ℚ) / 605)) + (53 : ℚ) / (15972 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119} : Finset ℕ), (s : ℚ) * (((798 : ℚ) / 605) - (w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({11} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 19
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 19
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((29280 : ℚ) / 25289) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 19 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((29280 : ℚ) / 25289) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 19 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 19 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 19 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 19 then 1 else 1) p) = 25289 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 19 * 19 ≤ D := by
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 19 * 19 = 19 * (12 * 19) := by ring
          _ ≤ 19 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({19} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 19)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 3 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 7 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 13 ({19} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 17 ({19} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 21 ({19} : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 21 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 39 ({19} : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 39 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 51 ({19} : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 91 ({19} : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 119 ({19} : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 221 ({19} : Finset ℕ)) = ((140 : ℚ) / 121) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 221 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 273 ({19} : Finset ℕ)) = ((140 : ℚ) / 121) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 273 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 357 ({19} : Finset ℕ)) = ((140 : ℚ) / 121) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 357 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa 663 ({19} : Finset ℕ)) = ((140 : ℚ) / 121) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 19 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({11} : Finset ℕ))) ×ˢ ((insert 19 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((29280 : ℚ) / 25289)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((29280 : ℚ) / 25289) - (w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) (C := ({19} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 19 ({11} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 23
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 23
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((35136 : ℚ) / 30613) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 23 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((35136 : ℚ) / 30613) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 23 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 23 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 23 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 23 then 1 else 1) p) = 30613 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 23 * 23 ≤ D := by
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 23 * 23 = 23 * (12 * 23) := by ring
          _ ≤ 23 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({23} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 23)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 3 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 7 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 13 ({23} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 17 ({23} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 21 ({23} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 39 ({23} : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 39 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 51 ({23} : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 91 ({23} : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 119 ({23} : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 221 ({23} : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 273 ({23} : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 273 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 357 ({23} : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 357 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa 663 ({23} : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 23 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({11} : Finset ℕ))) ×ˢ ((insert 23 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((35136 : ℚ) / 30613)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((35136 : ℚ) / 30613) - (w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) (C := ({23} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 23 ({11} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((43920 : ℚ) / 38599) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((43920 : ℚ) / 38599) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 29 then 1 else 1) p) = 38599 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 7 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 13 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 21 ({29} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 39 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 39 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 91 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 119 ({29} : Finset ℕ)) = ((360 : ℚ) / 319) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 221 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 273 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 319) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 357 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 357 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa 663 ({29} : Finset ℕ)) = ((3990 : ℚ) / 3509) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 29 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({11} : Finset ℕ))) ×ˢ ((insert 29 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((43920 : ℚ) / 38599)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((43920 : ℚ) / 38599) - (w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({11} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 31
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 31 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 31
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((46848 : ℚ) / 41261) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 31 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 31 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 31 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((46848 : ℚ) / 41261) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 31 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 31 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 31 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 31 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 31 then 1 else 1) p) = 41261 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 31 * 31 ≤ D := by
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 31 * 31 = 31 * (12 * 31) := by ring
          _ ≤ 31 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({31} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 31)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 3 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 7 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 13 ({31} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 17 ({31} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 21 ({31} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 39 ({31} : Finset ℕ)) = ((384 : ℚ) / 341) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 39 = ((1 : ℚ) / 341) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(11, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 51 ({31} : Finset ℕ)) = ((384 : ℚ) / 341) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 341) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 91 ({31} : Finset ℕ)) = ((384 : ℚ) / 341) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 341) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 119 ({31} : Finset ℕ)) = ((384 : ℚ) / 341) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 341) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 221 ({31} : Finset ℕ)) = ((4256 : ℚ) / 3751) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 341) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 273 ({31} : Finset ℕ)) = ((4256 : ℚ) / 3751) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 341) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 357 ({31} : Finset ℕ)) = ((4256 : ℚ) / 3751) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 357 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa 663 ({31} : Finset ℕ)) = ((4256 : ℚ) / 3751) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 31 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({11} : Finset ℕ))) ×ˢ ((insert 31 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((46848 : ℚ) / 41261)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((46848 : ℚ) / 41261) - (w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) (C := ({31} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 31 ({11} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 37
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 37 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 37
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((55632 : ℚ) / 49247) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 37 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 37 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 37 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((55632 : ℚ) / 49247) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 37 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 37 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 37 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 37 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 37 then 1 else 1) p) = 49247 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 37 * 37 ≤ D := by
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 37 * 37 = 37 * (12 * 37) := by ring
          _ ≤ 37 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({37} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 37)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 3 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 7 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 13 ({37} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 17 ({37} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 21 ({37} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 39 ({37} : Finset ℕ)) = ((456 : ℚ) / 407) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 39 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 51 ({37} : Finset ℕ)) = ((456 : ℚ) / 407) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 91 ({37} : Finset ℕ)) = ((456 : ℚ) / 407) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 119 ({37} : Finset ℕ)) = ((456 : ℚ) / 407) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 221 ({37} : Finset ℕ)) = ((5054 : ℚ) / 4477) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 273 ({37} : Finset ℕ)) = ((5054 : ℚ) / 4477) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 357 ({37} : Finset ℕ)) = ((5054 : ℚ) / 4477) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 407) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa 663 ({37} : Finset ℕ)) = ((5054 : ℚ) / 4477) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 37 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({11} : Finset ℕ))) ×ˢ ((insert 37 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((55632 : ℚ) / 49247)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((55632 : ℚ) / 49247) - (w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) (C := ({37} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 37 ({11} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 41
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 41 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 41
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((61488 : ℚ) / 54571) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 41 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 41 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 41 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((61488 : ℚ) / 54571) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 41 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 41 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 41 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 41 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 41 then 1 else 1) p) = 54571 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 41 * 41 ≤ D := by
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 41 * 41 = 41 * (12 * 41) := by ring
          _ ≤ 41 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({41} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 41)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 3 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 7 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 13 ({41} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 17 ({41} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 21 ({41} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 39 ({41} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 51 ({41} : Finset ℕ)) = ((504 : ℚ) / 451) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 451) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 91 ({41} : Finset ℕ)) = ((504 : ℚ) / 451) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 451) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 119 ({41} : Finset ℕ)) = ((504 : ℚ) / 451) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 451) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 221 ({41} : Finset ℕ)) = ((5586 : ℚ) / 4961) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 451) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 273 ({41} : Finset ℕ)) = ((5586 : ℚ) / 4961) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 451) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 357 ({41} : Finset ℕ)) = ((5586 : ℚ) / 4961) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 451) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa 663 ({41} : Finset ℕ)) = ((5586 : ℚ) / 4961) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 41 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({11} : Finset ℕ))) ×ˢ ((insert 41 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((61488 : ℚ) / 54571)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((61488 : ℚ) / 54571) - (w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) (C := ({41} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 41 ({11} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 43
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 43 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 43
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((5856 : ℚ) / 5203) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 43 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 43 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 43 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5856 : ℚ) / 5203) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 43 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 43 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 43 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 43 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 43 then 1 else 1) p) = 57233 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 43 * 43 ≤ D := by
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 43 * 43 = 43 * (12 * 43) := by ring
          _ ≤ 43 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({43} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 43)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 3 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 7 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 13 ({43} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 17 ({43} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 21 ({43} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 39 ({43} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 51 ({43} : Finset ℕ)) = ((48 : ℚ) / 43) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 473) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 91 ({43} : Finset ℕ)) = ((48 : ℚ) / 43) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 473) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 119 ({43} : Finset ℕ)) = ((48 : ℚ) / 43) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 473) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 221 ({43} : Finset ℕ)) = ((532 : ℚ) / 473) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 473) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 273 ({43} : Finset ℕ)) = ((532 : ℚ) / 473) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 473) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 357 ({43} : Finset ℕ)) = ((532 : ℚ) / 473) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 473) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa 663 ({43} : Finset ℕ)) = ((532 : ℚ) / 473) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 43 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({11} : Finset ℕ))) ×ˢ ((insert 43 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5856 : ℚ) / 5203)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((5856 : ℚ) / 5203) - (w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) (C := ({43} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 43 ({11} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 47
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 47 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 47
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((70272 : ℚ) / 62557) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 47 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 47 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 47 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((70272 : ℚ) / 62557) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 47 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 47 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 47 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 47 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 47 then 1 else 1) p) = 62557 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 47 * 47 ≤ D := by
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 47 * 47 = 47 * (12 * 47) := by ring
          _ ≤ 47 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({47} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 47)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 3 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 7 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 13 ({47} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 17 ({47} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 21 ({47} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 39 ({47} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 51 ({47} : Finset ℕ)) = ((576 : ℚ) / 517) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 51 = ((1 : ℚ) / 517) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 91 ({47} : Finset ℕ)) = ((576 : ℚ) / 517) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 517) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 119 ({47} : Finset ℕ)) = ((576 : ℚ) / 517) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 517) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 221 ({47} : Finset ℕ)) = ((6384 : ℚ) / 5687) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 517) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 273 ({47} : Finset ℕ)) = ((6384 : ℚ) / 5687) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 517) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 357 ({47} : Finset ℕ)) = ((6384 : ℚ) / 5687) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 517) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa 663 ({47} : Finset ℕ)) = ((6384 : ℚ) / 5687) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 47 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({11} : Finset ℕ))) ×ˢ ((insert 47 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((70272 : ℚ) / 62557)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((70272 : ℚ) / 62557) - (w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) (C := ({47} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 47 ({11} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 53
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 53 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 53
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((79056 : ℚ) / 70543) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 53 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 53 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 53 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((79056 : ℚ) / 70543) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 53 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 53 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 53 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 53 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 53 then 1 else 1) p) = 70543 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 53 * 53 ≤ D := by
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 53 * 53 = 53 * (12 * 53) := by ring
          _ ≤ 53 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({53} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 53)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 3 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 7 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 13 ({53} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 17 ({53} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 21 ({53} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 39 ({53} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 51 ({53} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 51 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 91 ({53} : Finset ℕ)) = ((648 : ℚ) / 583) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 583) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 119 ({53} : Finset ℕ)) = ((648 : ℚ) / 583) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 583) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 221 ({53} : Finset ℕ)) = ((7182 : ℚ) / 6413) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 583) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 273 ({53} : Finset ℕ)) = ((7182 : ℚ) / 6413) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 583) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 357 ({53} : Finset ℕ)) = ((7182 : ℚ) / 6413) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 583) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa 663 ({53} : Finset ℕ)) = ((7182 : ℚ) / 6413) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 53 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({11} : Finset ℕ))) ×ˢ ((insert 53 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((79056 : ℚ) / 70543)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((79056 : ℚ) / 70543) - (w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) (C := ({53} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 53 ({11} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 59
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 59 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 59
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((87840 : ℚ) / 78529) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 59 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 59 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 59 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((87840 : ℚ) / 78529) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 59 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 59 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 59 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 59 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 59 then 1 else 1) p) = 78529 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 59 * 59 ≤ D := by
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 59 * 59 = 59 * (12 * 59) := by ring
          _ ≤ 59 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({59} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 59)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 3 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 7 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 13 ({59} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 17 ({59} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 21 ({59} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 39 ({59} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 51 ({59} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 51 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 91 ({59} : Finset ℕ)) = ((720 : ℚ) / 649) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 649) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 119 ({59} : Finset ℕ)) = ((720 : ℚ) / 649) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 649) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 221 ({59} : Finset ℕ)) = ((7980 : ℚ) / 7139) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 649) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 273 ({59} : Finset ℕ)) = ((7980 : ℚ) / 7139) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 649) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 357 ({59} : Finset ℕ)) = ((7980 : ℚ) / 7139) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 649) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa 663 ({59} : Finset ℕ)) = ((7980 : ℚ) / 7139) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 59 ({11} : Finset ℕ)) 663 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({11} : Finset ℕ))) ×ˢ ((insert 59 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((87840 : ℚ) / 78529)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((87840 : ℚ) / 78529) - (w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) (C := ({59} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 59 ({11} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 61
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 61 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 61
        omega
      · show 3 ≤ D.factorization 11
        rw [hexpD 11 (haqD 11 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 11 ^ D'.factorization 11 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 11 ^ D'.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((1488 : ℚ) / 1331) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 61 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 61 ({11} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 61 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1488 : ℚ) / 1331) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 175692 ≤ D := by
      have hprodle : (∏ p ∈ (insert 61 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 61 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 61 ({11} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 61 ({11} : Finset ℕ)), p ^ (fun p => if p = 11 then 3 else if p = 61 then 1 else 1) p) = 81191 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 175692 ≤ D := by
        have hED0 : w8Cofactor D 11 * 11 ^ D.factorization 11 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 11)
        have hres0 : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 11 ^ 3 ≤ 11 ^ D.factorization 11 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 11 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 11) * 11 ^ 3 ≤ w8Cofactor D 11 * 11 ^ D.factorization 11 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 175692 = (12 * 11) * 11 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 61 * 61 ≤ D := by
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 61 * 61 = 61 * (12 * 61) := by ring
          _ ≤ 61 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({61} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 13, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 61)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 13, 17} : Finset ℕ), r) = 4641 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 3 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 7 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 13 ({61} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 17 ({61} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 21 ({61} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 39 ({61} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 51 ({61} : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 51 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 91 ({61} : Finset ℕ)) = ((744 : ℚ) / 671) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 91 = ((1 : ℚ) / 671) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(11, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 119 ({61} : Finset ℕ)) = ((744 : ℚ) / 671) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 119 = ((1 : ℚ) / 671) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(11, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 221 ({61} : Finset ℕ)) = ((8246 : ℚ) / 7381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 221 = ((1 : ℚ) / 671) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 221 ≤ x.1 * x.2 ∧ x.1 < 221 ∧ x.2 < 221) = {(11, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 273 ({61} : Finset ℕ)) = ((8246 : ℚ) / 7381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 273 = ((1 : ℚ) / 671) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(11, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 357 ({61} : Finset ℕ)) = ((8246 : ℚ) / 7381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 357 = ((1 : ℚ) / 671) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(11, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa 663 ({61} : Finset ℕ)) = ((8246 : ℚ) / 7381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 61 ({11} : Finset ℕ)) 663 = ((1 : ℚ) / 671) := by
      unfold w20Cross2
      rw [show (((insert 61 ({11} : Finset ℕ))) ×ˢ ((insert 61 ({11} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 663 ≤ x.1 * x.2 ∧ x.1 < 663 ∧ x.2 < 663) = {(11, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1488 : ℚ) / 1331)) + (53 : ℚ) / (175692 : ℚ) ≤
        ∑ s ∈ ({3, 7, 13, 17, 21, 39, 51, 91, 119, 221, 273, 357, 663} : Finset ℕ), (s : ℚ) * (((1488 : ℚ) / 1331) - (w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({11} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) (C := ({61} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 61 ({11} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({11} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_qd_28 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 13 then 2 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 5 * 13 ^ D'.factorization 13 := by
          unfold w8Cofactor
          rw [hexpD 17 (haqD 17 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (13 ^ D'.factorization 13 * 17 ^ D'.factorization 17) =
              17 ^ D'.factorization 17 * (5 * 13 ^ D'.factorization 13) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hbD' : 17 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 13 ^ D'.factorization 13 ≤ 5 * 13 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 * 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 13 = 5 * 17 ^ D'.factorization 17 := by
          unfold w8Cofactor
          rw [hexpD 13 (haqD 13 (by decide))]
          nth_rewrite 1 [hDeq]
          nth_rewrite 1 [hDeqD']
          rw [show 5 * (13 ^ D'.factorization 13 * 17 ^ D'.factorization 17) =
              13 ^ D'.factorization 13 * (5 * 17 ^ D'.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 13 by norm_num))
        have hbD' : 13 ∣ D' := (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
        have hresb : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (hDeq.symm ▸ dvd_mul_of_dvd_right hbD' 5)
        rw [hcof] at hresb
        have hpow : 5 * 17 ^ D'.factorization 17 ≤ 5 * 17 ^ (2 - 1) :=
          Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at hpow hresb
        omega
    have ht : ((337086 : ℚ) / 244205) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 13 then 2 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 13 then 2 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((337086 : ℚ) / 244205) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 244205 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 13 then 2 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 13 then 2 else if p = 17 then 2 else 1) p) = 244205 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({5} : Finset ℕ)) = ((1512 : ℚ) / 1105) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 21 = ((7 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17), (5, 13), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((1512 : ℚ) / 1105) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 33 = ((7 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17), (5, 13), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({5} : Finset ℕ)) = ((1512 : ℚ) / 1105) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 77 = ((18 : ℚ) / 1105) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa 231 ({5} : Finset ℕ)) = ((19764 : ℚ) / 14365) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13, 17} : Finset ℕ))) ×ˢ ((insert 5 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((337086 : ℚ) / 244205)) + (53 : ℚ) / (244205 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((337086 : ℚ) / 244205) - (w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({13, 17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 19
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 19
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((5040 : ℚ) / 4199) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 19 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5040 : ℚ) / 4199) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ (insert 19 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 19 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 19 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 4199 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 4332 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 1 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 1 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 4332 = (12 * 19) * 19 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 19 * 19 ≤ D := by
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 19 * 19 = 19 * (12 * 19) := by ring
          _ ≤ 19 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({19} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 19)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({19} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 21 = ((49 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17), (13, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({19} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 33 = ((49 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17), (13, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({19} : Finset ℕ)) = ((5040 : ℚ) / 4199) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 77 = ((49 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa 231 ({19} : Finset ℕ)) = ((65880 : ℚ) / 54587) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) 231 = ((30 : ℚ) / 4199) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13, 17} : Finset ℕ))) ×ˢ ((insert 19 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5040 : ℚ) / 4199)) + (53 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((5040 : ℚ) / 4199) - (w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) (C := ({19} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 19 ({13, 17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 23
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 23
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((6048 : ℚ) / 5083) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 23 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6048 : ℚ) / 5083) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ (insert 23 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 23 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 23 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 5083 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 6348 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 1 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 1 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 6348 = (12 * 23) * 23 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 23 * 23 ≤ D := by
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 23 * 23 = 23 * (12 * 23) := by ring
          _ ≤ 23 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({23} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 23)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({23} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({23} : Finset ℕ)) = ((6048 : ℚ) / 5083) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 33 = ((53 : ℚ) / 5083) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17), (13, 23), (17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({23} : Finset ℕ)) = ((6048 : ℚ) / 5083) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) 77 = ((53 : ℚ) / 5083) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13, 17} : Finset ℕ))) ×ˢ ((insert 23 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 23), (17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6048 : ℚ) / 5083)) + (53 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((6048 : ℚ) / 5083) - (w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) (C := ({23} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 23 ({13, 17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((7560 : ℚ) / 6409) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7560 : ℚ) / 6409) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 10092 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 29 then 1 else 1) p) = 6409 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 10092 ≤ D := by
        have hED0 : w8Cofactor D 29 * 29 ^ D.factorization 29 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 29)
        have hres0 : 12 * 29 ≤ w8Cofactor D 29 :=
          hres 29 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 29 ^ 1 ≤ 29 ^ D.factorization 29 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 29 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 29) * 29 ^ 1 ≤ w8Cofactor D 29 * 29 ^ D.factorization 29 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 10092 = (12 * 29) * 29 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({29} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((7560 : ℚ) / 6409) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 33 = ((59 : ℚ) / 6409) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17), (13, 29), (17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({29} : Finset ℕ)) = ((7560 : ℚ) / 6409) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) 77 = ((59 : ℚ) / 6409) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13, 17} : Finset ℕ))) ×ˢ ((insert 29 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 29), (17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7560 : ℚ) / 6409)) + (53 : ℚ) / (10092 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((7560 : ℚ) / 6409) - (w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({13, 17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 31
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 31 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 31
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((8064 : ℚ) / 6851) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 31 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 31 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 31 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8064 : ℚ) / 6851) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 11532 ≤ D := by
      have hprodle : (∏ p ∈ (insert 31 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 31 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 31 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 31 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 31 then 1 else 1) p) = 6851 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 11532 ≤ D := by
        have hED0 : w8Cofactor D 31 * 31 ^ D.factorization 31 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 31)
        have hres0 : 12 * 31 ≤ w8Cofactor D 31 :=
          hres 31 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 31 ^ 1 ≤ 31 ^ D.factorization 31 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 31 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 31) * 31 ^ 1 ≤ w8Cofactor D 31 * 31 ^ D.factorization 31 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 11532 = (12 * 31) * 31 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 31 * 31 ≤ D := by
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 31 * 31 = 31 * (12 * 31) := by ring
          _ ≤ 31 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({31} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 31)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({31} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({31} : Finset ℕ)) = ((8064 : ℚ) / 6851) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 33 = ((61 : ℚ) / 6851) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17), (13, 31), (17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({31} : Finset ℕ)) = ((8064 : ℚ) / 6851) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) 77 = ((61 : ℚ) / 6851) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13, 17} : Finset ℕ))) ×ˢ ((insert 31 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 31), (17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8064 : ℚ) / 6851)) + (53 : ℚ) / (11532 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((8064 : ℚ) / 6851) - (w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) (C := ({31} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 31 ({13, 17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 37
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 37 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 37
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((9576 : ℚ) / 8177) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 37 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 37 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 37 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((9576 : ℚ) / 8177) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 16428 ≤ D := by
      have hprodle : (∏ p ∈ (insert 37 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 37 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 37 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 37 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 37 then 1 else 1) p) = 8177 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 16428 ≤ D := by
        have hED0 : w8Cofactor D 37 * 37 ^ D.factorization 37 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 37)
        have hres0 : 12 * 37 ≤ w8Cofactor D 37 :=
          hres 37 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 37 ^ 1 ≤ 37 ^ D.factorization 37 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 37 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 37) * 37 ^ 1 ≤ w8Cofactor D 37 * 37 ^ D.factorization 37 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 16428 = (12 * 37) * 37 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 37 * 37 ≤ D := by
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 37 * 37 = 37 * (12 * 37) := by ring
          _ ≤ 37 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({37} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 37)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({37} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({37} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({37} : Finset ℕ)) = ((9576 : ℚ) / 8177) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) 77 = ((67 : ℚ) / 8177) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13, 17} : Finset ℕ))) ×ˢ ((insert 37 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 37), (17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((9576 : ℚ) / 8177)) + (53 : ℚ) / (16428 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((9576 : ℚ) / 8177) - (w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) (C := ({37} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 37 ({13, 17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 41
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 41 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 41
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((10584 : ℚ) / 9061) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 41 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 41 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 41 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((10584 : ℚ) / 9061) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 20172 ≤ D := by
      have hprodle : (∏ p ∈ (insert 41 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 41 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 41 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 41 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 41 then 1 else 1) p) = 9061 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 20172 ≤ D := by
        have hED0 : w8Cofactor D 41 * 41 ^ D.factorization 41 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 41)
        have hres0 : 12 * 41 ≤ w8Cofactor D 41 :=
          hres 41 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 41 ^ 1 ≤ 41 ^ D.factorization 41 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 41 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 41) * 41 ^ 1 ≤ w8Cofactor D 41 * 41 ^ D.factorization 41 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 20172 = (12 * 41) * 41 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 41 * 41 ≤ D := by
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 41 * 41 = 41 * (12 * 41) := by ring
          _ ≤ 41 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({41} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 41)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({41} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({41} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({41} : Finset ℕ)) = ((10584 : ℚ) / 9061) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) 77 = ((71 : ℚ) / 9061) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13, 17} : Finset ℕ))) ×ˢ ((insert 41 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 41), (17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((10584 : ℚ) / 9061)) + (53 : ℚ) / (20172 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((10584 : ℚ) / 9061) - (w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) (C := ({41} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 41 ({13, 17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 43
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 43 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 43
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((11088 : ℚ) / 9503) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 43 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 43 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 43 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((11088 : ℚ) / 9503) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 22188 ≤ D := by
      have hprodle : (∏ p ∈ (insert 43 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 43 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 43 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 43 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 43 then 1 else 1) p) = 9503 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 22188 ≤ D := by
        have hED0 : w8Cofactor D 43 * 43 ^ D.factorization 43 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 43)
        have hres0 : 12 * 43 ≤ w8Cofactor D 43 :=
          hres 43 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 43 ^ 1 ≤ 43 ^ D.factorization 43 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 43 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 43) * 43 ^ 1 ≤ w8Cofactor D 43 * 43 ^ D.factorization 43 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 22188 = (12 * 43) * 43 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 43 * 43 ≤ D := by
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 43 * 43 = 43 * (12 * 43) := by ring
          _ ≤ 43 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({43} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 43)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({43} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({43} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({43} : Finset ℕ)) = ((11088 : ℚ) / 9503) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) 77 = ((73 : ℚ) / 9503) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13, 17} : Finset ℕ))) ×ˢ ((insert 43 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 43), (17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((11088 : ℚ) / 9503)) + (53 : ℚ) / (22188 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((11088 : ℚ) / 9503) - (w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) (C := ({43} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 43 ({13, 17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 47
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 47 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 47
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((12096 : ℚ) / 10387) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 47 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 47 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 47 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((12096 : ℚ) / 10387) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 26508 ≤ D := by
      have hprodle : (∏ p ∈ (insert 47 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 47 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 47 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 47 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 47 then 1 else 1) p) = 10387 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 26508 ≤ D := by
        have hED0 : w8Cofactor D 47 * 47 ^ D.factorization 47 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 47)
        have hres0 : 12 * 47 ≤ w8Cofactor D 47 :=
          hres 47 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 47 ^ 1 ≤ 47 ^ D.factorization 47 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 47 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 47) * 47 ^ 1 ≤ w8Cofactor D 47 * 47 ^ D.factorization 47 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 26508 = (12 * 47) * 47 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 47 * 47 ≤ D := by
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 47 * 47 = 47 * (12 * 47) := by ring
          _ ≤ 47 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({47} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 47)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({47} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({47} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({47} : Finset ℕ)) = ((12096 : ℚ) / 10387) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) 77 = ((77 : ℚ) / 10387) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13, 17} : Finset ℕ))) ×ˢ ((insert 47 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 47), (17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((12096 : ℚ) / 10387)) + (53 : ℚ) / (26508 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((12096 : ℚ) / 10387) - (w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) (C := ({47} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 47 ({13, 17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 53
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 53 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 53
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((13608 : ℚ) / 11713) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 53 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 53 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 53 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((13608 : ℚ) / 11713) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 33708 ≤ D := by
      have hprodle : (∏ p ∈ (insert 53 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 53 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 53 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 53 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 53 then 1 else 1) p) = 11713 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 33708 ≤ D := by
        have hED0 : w8Cofactor D 53 * 53 ^ D.factorization 53 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 53)
        have hres0 : 12 * 53 ≤ w8Cofactor D 53 :=
          hres 53 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 53 ^ 1 ≤ 53 ^ D.factorization 53 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 53 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 53) * 53 ^ 1 ≤ w8Cofactor D 53 * 53 ^ D.factorization 53 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 33708 = (12 * 53) * 53 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 53 * 53 ≤ D := by
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 53 * 53 = 53 * (12 * 53) := by ring
          _ ≤ 53 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({53} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 53)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({53} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({53} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({53} : Finset ℕ)) = ((13608 : ℚ) / 11713) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) 77 = ((83 : ℚ) / 11713) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13, 17} : Finset ℕ))) ×ˢ ((insert 53 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 53), (17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((13608 : ℚ) / 11713)) + (53 : ℚ) / (33708 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((13608 : ℚ) / 11713) - (w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) (C := ({53} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 53 ({13, 17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 59
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 59 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 59
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((15120 : ℚ) / 13039) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 59 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 59 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 59 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((15120 : ℚ) / 13039) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 41772 ≤ D := by
      have hprodle : (∏ p ∈ (insert 59 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 59 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 59 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 59 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 59 then 1 else 1) p) = 13039 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 41772 ≤ D := by
        have hED0 : w8Cofactor D 59 * 59 ^ D.factorization 59 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 59)
        have hres0 : 12 * 59 ≤ w8Cofactor D 59 :=
          hres 59 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 59 ^ 1 ≤ 59 ^ D.factorization 59 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 59 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 59) * 59 ^ 1 ≤ w8Cofactor D 59 * 59 ^ D.factorization 59 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 41772 = (12 * 59) * 59 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 59 * 59 ≤ D := by
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 59 * 59 = 59 * (12 * 59) := by ring
          _ ≤ 59 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({59} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 59)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({59} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({59} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({59} : Finset ℕ)) = ((15120 : ℚ) / 13039) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) 77 = ((89 : ℚ) / 13039) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13, 17} : Finset ℕ))) ×ˢ ((insert 59 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 59), (17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((15120 : ℚ) / 13039)) + (53 : ℚ) / (41772 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((15120 : ℚ) / 13039) - (w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) (C := ({59} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 59 ({13, 17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 61
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 61 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 61
        omega
      · show 1 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
      · show 1 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        exact (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
    have ht : ((15624 : ℚ) / 13481) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 61 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 61 ({13, 17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 61 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((15624 : ℚ) / 13481) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 44652 ≤ D := by
      have hprodle : (∏ p ∈ (insert 61 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 61 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 61 ({13, 17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 61 ({13, 17} : Finset ℕ)), p ^ (fun p => if p = 13 then 1 else if p = 17 then 1 else if p = 61 then 1 else 1) p) = 13481 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 44652 ≤ D := by
        have hED0 : w8Cofactor D 61 * 61 ^ D.factorization 61 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 61)
        have hres0 : 12 * 61 ≤ w8Cofactor D 61 :=
          hres 61 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 61 ^ 1 ≤ 61 ^ D.factorization 61 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 61 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 61) * 61 ^ 1 ≤ w8Cofactor D 61 * 61 ^ D.factorization 61 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 44652 = (12 * 61) * 61 ^ 1 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 61 * 61 ≤ D := by
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 61 * 61 = 61 * (12 * 61) := by ring
          _ ≤ 61 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({61} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 61)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 21, 33, 77} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11} : Finset ℕ), r) = 231 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 3 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 7 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 11 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 21 ({61} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 21 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 33 ({61} : Finset ℕ)) = ((252 : ℚ) / 221) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 33 = ((1 : ℚ) / 221) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa 77 ({61} : Finset ℕ)) = ((15624 : ℚ) / 13481) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) 77 = ((7 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13, 17} : Finset ℕ))) ×ˢ ((insert 61 ({13, 17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 17), (13, 61), (17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((15624 : ℚ) / 13481)) + (53 : ℚ) / (44652 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((15624 : ℚ) / 13481) - (w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) (C := ({61} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 61 ({13, 17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({13, 17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_qd_29 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 13 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((1098 : ℚ) / 845) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 13 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 13 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1098 : ℚ) / 845) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 26364 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({13} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 13 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({13} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 13 then 2 else 1) p) = 845 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 26364 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 2 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 2 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 26364 = (12 * 13) * 13 ^ 2 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 7 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 17 ({5} : Finset ℕ)) = ((84 : ℚ) / 65) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 17 = ((1 : ℚ) / 65) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = {(5, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 21 ({5} : Finset ℕ)) = ((84 : ℚ) / 65) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 21 = ((1 : ℚ) / 65) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(5, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((84 : ℚ) / 65) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 33 = ((1 : ℚ) / 65) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(5, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 51 ({5} : Finset ℕ)) = ((84 : ℚ) / 65) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 65) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(5, 13)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 77 ({5} : Finset ℕ)) = ((84 : ℚ) / 65) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 77 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa 119 ({5} : Finset ℕ)) = ((84 : ℚ) / 65) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 5 ({13} : Finset ℕ)) 119 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({13} : Finset ℕ))) ×ˢ ((insert 5 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1098 : ℚ) / 845)) + (53 : ℚ) / (26364 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119} : Finset ℕ), (s : ℚ) * (((1098 : ℚ) / 845) - (w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({13} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 19
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 19
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((47600 : ℚ) / 41743) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 19 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((47600 : ℚ) / 41743) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 19 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 19 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 19 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 19 then 1 else 1) p) = 41743 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 19 * 19 ≤ D := by
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 19 * 19 = 19 * (12 * 19) := by ring
          _ ≤ 19 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({19} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 19)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 3 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 7 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 11 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 17 ({19} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 21 ({19} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 21 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 33 ({19} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 33 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 51 ({19} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 77 ({19} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 119 ({19} : Finset ℕ)) = ((280 : ℚ) / 247) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 187 ({19} : Finset ℕ)) = ((3660 : ℚ) / 3211) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 231 ({19} : Finset ℕ)) = ((3660 : ℚ) / 3211) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 247) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 357 ({19} : Finset ℕ)) = ((3660 : ℚ) / 3211) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 357 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 561 ({19} : Finset ℕ)) = ((3660 : ℚ) / 3211) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa 1309 ({19} : Finset ℕ)) = ((3660 : ℚ) / 3211) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 19 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({13} : Finset ℕ))) ×ˢ ((insert 19 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((47600 : ℚ) / 41743)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((47600 : ℚ) / 41743) - (w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) (C := ({19} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 19 ({13} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 23
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 23
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((57120 : ℚ) / 50531) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 23 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((57120 : ℚ) / 50531) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 23 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 23 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 23 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 23 then 1 else 1) p) = 50531 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 23 * 23 ≤ D := by
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 23 * 23 = 23 * (12 * 23) := by ring
          _ ≤ 23 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({23} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 23)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 3 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 7 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 11 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 17 ({23} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 21 ({23} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 33 ({23} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 33 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 51 ({23} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 77 ({23} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 119 ({23} : Finset ℕ)) = ((336 : ℚ) / 299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 187 ({23} : Finset ℕ)) = ((4392 : ℚ) / 3887) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 231 ({23} : Finset ℕ)) = ((4392 : ℚ) / 3887) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 299) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 357 ({23} : Finset ℕ)) = ((4392 : ℚ) / 3887) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 357 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 561 ({23} : Finset ℕ)) = ((4392 : ℚ) / 3887) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa 1309 ({23} : Finset ℕ)) = ((4392 : ℚ) / 3887) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 23 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({13} : Finset ℕ))) ×ˢ ((insert 23 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((57120 : ℚ) / 50531)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((57120 : ℚ) / 50531) - (w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) (C := ({23} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 23 ({13} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((71400 : ℚ) / 63713) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((71400 : ℚ) / 63713) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 29 then 1 else 1) p) = 63713 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 7 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 17 ({29} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 21 ({29} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((420 : ℚ) / 377) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 33 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 51 ({29} : Finset ℕ)) = ((420 : ℚ) / 377) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 77 ({29} : Finset ℕ)) = ((420 : ℚ) / 377) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 119 ({29} : Finset ℕ)) = ((420 : ℚ) / 377) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 187 ({29} : Finset ℕ)) = ((5490 : ℚ) / 4901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 231 ({29} : Finset ℕ)) = ((5490 : ℚ) / 4901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 357 ({29} : Finset ℕ)) = ((5490 : ℚ) / 4901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 377) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 561 ({29} : Finset ℕ)) = ((5490 : ℚ) / 4901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa 1309 ({29} : Finset ℕ)) = ((5490 : ℚ) / 4901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 29 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({13} : Finset ℕ))) ×ˢ ((insert 29 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((71400 : ℚ) / 63713)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((71400 : ℚ) / 63713) - (w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({13} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 31
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 31 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 31
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((76160 : ℚ) / 68107) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 31 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 31 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 31 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((76160 : ℚ) / 68107) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 31 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 31 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 31 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 31 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 31 then 1 else 1) p) = 68107 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 31 * 31 ≤ D := by
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 31 * 31 = 31 * (12 * 31) := by ring
          _ ≤ 31 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({31} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 31)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 3 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 7 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 11 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 17 ({31} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 21 ({31} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 33 ({31} : Finset ℕ)) = ((448 : ℚ) / 403) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 33 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 51 ({31} : Finset ℕ)) = ((448 : ℚ) / 403) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 77 ({31} : Finset ℕ)) = ((448 : ℚ) / 403) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 119 ({31} : Finset ℕ)) = ((448 : ℚ) / 403) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 187 ({31} : Finset ℕ)) = ((5856 : ℚ) / 5239) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 231 ({31} : Finset ℕ)) = ((5856 : ℚ) / 5239) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 357 ({31} : Finset ℕ)) = ((5856 : ℚ) / 5239) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 403) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 561 ({31} : Finset ℕ)) = ((5856 : ℚ) / 5239) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa 1309 ({31} : Finset ℕ)) = ((5856 : ℚ) / 5239) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 31 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({13} : Finset ℕ))) ×ˢ ((insert 31 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((76160 : ℚ) / 68107)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((76160 : ℚ) / 68107) - (w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) (C := ({31} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 31 ({13} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 37
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 37 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 37
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((90440 : ℚ) / 81289) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 37 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 37 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 37 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((90440 : ℚ) / 81289) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 37 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 37 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 37 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 37 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 37 then 1 else 1) p) = 81289 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 37 * 37 ≤ D := by
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 37 * 37 = 37 * (12 * 37) := by ring
          _ ≤ 37 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({37} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 37)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 3 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 7 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 11 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 17 ({37} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 21 ({37} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 33 ({37} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 51 ({37} : Finset ℕ)) = ((532 : ℚ) / 481) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 481) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 77 ({37} : Finset ℕ)) = ((532 : ℚ) / 481) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 481) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 119 ({37} : Finset ℕ)) = ((532 : ℚ) / 481) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 481) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 187 ({37} : Finset ℕ)) = ((6954 : ℚ) / 6253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 481) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 231 ({37} : Finset ℕ)) = ((6954 : ℚ) / 6253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 481) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 357 ({37} : Finset ℕ)) = ((6954 : ℚ) / 6253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 481) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 561 ({37} : Finset ℕ)) = ((6954 : ℚ) / 6253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa 1309 ({37} : Finset ℕ)) = ((6954 : ℚ) / 6253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 37 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({13} : Finset ℕ))) ×ˢ ((insert 37 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((90440 : ℚ) / 81289)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((90440 : ℚ) / 81289) - (w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) (C := ({37} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 37 ({13} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 41
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 41 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 41
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((99960 : ℚ) / 90077) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 41 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 41 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 41 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((99960 : ℚ) / 90077) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 41 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 41 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 41 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 41 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 41 then 1 else 1) p) = 90077 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 41 * 41 ≤ D := by
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 41 * 41 = 41 * (12 * 41) := by ring
          _ ≤ 41 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({41} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 41)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 3 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 7 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 11 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 17 ({41} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 21 ({41} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 33 ({41} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 51 ({41} : Finset ℕ)) = ((588 : ℚ) / 533) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 533) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 77 ({41} : Finset ℕ)) = ((588 : ℚ) / 533) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 533) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 119 ({41} : Finset ℕ)) = ((588 : ℚ) / 533) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 533) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 187 ({41} : Finset ℕ)) = ((7686 : ℚ) / 6929) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 533) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 231 ({41} : Finset ℕ)) = ((7686 : ℚ) / 6929) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 533) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 357 ({41} : Finset ℕ)) = ((7686 : ℚ) / 6929) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 533) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 561 ({41} : Finset ℕ)) = ((7686 : ℚ) / 6929) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa 1309 ({41} : Finset ℕ)) = ((7686 : ℚ) / 6929) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 41 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({13} : Finset ℕ))) ×ˢ ((insert 41 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((99960 : ℚ) / 90077)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((99960 : ℚ) / 90077) - (w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) (C := ({41} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 41 ({13} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 43
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 43 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 43
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((104720 : ℚ) / 94471) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 43 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 43 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 43 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((104720 : ℚ) / 94471) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 43 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 43 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 43 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 43 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 43 then 1 else 1) p) = 94471 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 43 * 43 ≤ D := by
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 43 * 43 = 43 * (12 * 43) := by ring
          _ ≤ 43 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({43} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 43)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 3 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 7 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 11 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 17 ({43} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 21 ({43} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 33 ({43} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 51 ({43} : Finset ℕ)) = ((616 : ℚ) / 559) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 559) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 77 ({43} : Finset ℕ)) = ((616 : ℚ) / 559) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 559) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 119 ({43} : Finset ℕ)) = ((616 : ℚ) / 559) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 559) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 187 ({43} : Finset ℕ)) = ((8052 : ℚ) / 7267) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 559) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 231 ({43} : Finset ℕ)) = ((8052 : ℚ) / 7267) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 559) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 357 ({43} : Finset ℕ)) = ((8052 : ℚ) / 7267) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 559) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 561 ({43} : Finset ℕ)) = ((8052 : ℚ) / 7267) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 561 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa 1309 ({43} : Finset ℕ)) = ((8052 : ℚ) / 7267) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 43 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({13} : Finset ℕ))) ×ˢ ((insert 43 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((104720 : ℚ) / 94471)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((104720 : ℚ) / 94471) - (w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) (C := ({43} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 43 ({13} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 47
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 47 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 47
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((114240 : ℚ) / 103259) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 47 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 47 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 47 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((114240 : ℚ) / 103259) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 47 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 47 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 47 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 47 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 47 then 1 else 1) p) = 103259 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 47 * 47 ≤ D := by
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 47 * 47 = 47 * (12 * 47) := by ring
          _ ≤ 47 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({47} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 47)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 3 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 7 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 11 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 17 ({47} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 21 ({47} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 33 ({47} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 51 ({47} : Finset ℕ)) = ((672 : ℚ) / 611) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 51 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 77 ({47} : Finset ℕ)) = ((672 : ℚ) / 611) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 119 ({47} : Finset ℕ)) = ((672 : ℚ) / 611) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 187 ({47} : Finset ℕ)) = ((8784 : ℚ) / 7943) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 231 ({47} : Finset ℕ)) = ((8784 : ℚ) / 7943) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 357 ({47} : Finset ℕ)) = ((8784 : ℚ) / 7943) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 561 ({47} : Finset ℕ)) = ((8784 : ℚ) / 7943) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 561 = ((1 : ℚ) / 611) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = {(13, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa 1309 ({47} : Finset ℕ)) = ((8784 : ℚ) / 7943) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 47 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({13} : Finset ℕ))) ×ˢ ((insert 47 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((114240 : ℚ) / 103259)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((114240 : ℚ) / 103259) - (w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) (C := ({47} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 47 ({13} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 53
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 53 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 53
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((128520 : ℚ) / 116441) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 53 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 53 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 53 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((128520 : ℚ) / 116441) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 53 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 53 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 53 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 53 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 53 then 1 else 1) p) = 116441 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 53 * 53 ≤ D := by
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 53 * 53 = 53 * (12 * 53) := by ring
          _ ≤ 53 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({53} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 53)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 3 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 7 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 11 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 17 ({53} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 21 ({53} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 33 ({53} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 51 ({53} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 51 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 77 ({53} : Finset ℕ)) = ((756 : ℚ) / 689) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 689) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 119 ({53} : Finset ℕ)) = ((756 : ℚ) / 689) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 689) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 187 ({53} : Finset ℕ)) = ((9882 : ℚ) / 8957) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 689) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 231 ({53} : Finset ℕ)) = ((9882 : ℚ) / 8957) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 689) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 357 ({53} : Finset ℕ)) = ((9882 : ℚ) / 8957) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 689) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 561 ({53} : Finset ℕ)) = ((9882 : ℚ) / 8957) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 561 = ((1 : ℚ) / 689) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = {(13, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa 1309 ({53} : Finset ℕ)) = ((9882 : ℚ) / 8957) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 53 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({13} : Finset ℕ))) ×ˢ ((insert 53 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((128520 : ℚ) / 116441)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((128520 : ℚ) / 116441) - (w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) (C := ({53} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 53 ({13} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 59
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 59 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 59
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((142800 : ℚ) / 129623) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 59 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 59 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 59 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((142800 : ℚ) / 129623) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 59 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 59 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 59 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 59 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 59 then 1 else 1) p) = 129623 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 59 * 59 ≤ D := by
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 59 * 59 = 59 * (12 * 59) := by ring
          _ ≤ 59 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({59} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 59)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 3 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 7 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 11 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 17 ({59} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 21 ({59} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 33 ({59} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 51 ({59} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 51 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 77 ({59} : Finset ℕ)) = ((840 : ℚ) / 767) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 767) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 119 ({59} : Finset ℕ)) = ((840 : ℚ) / 767) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 767) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 187 ({59} : Finset ℕ)) = ((10980 : ℚ) / 9971) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 767) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 231 ({59} : Finset ℕ)) = ((10980 : ℚ) / 9971) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 767) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 357 ({59} : Finset ℕ)) = ((10980 : ℚ) / 9971) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 767) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 561 ({59} : Finset ℕ)) = ((10980 : ℚ) / 9971) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 561 = ((1 : ℚ) / 767) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = {(13, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa 1309 ({59} : Finset ℕ)) = ((10980 : ℚ) / 9971) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 59 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({13} : Finset ℕ))) ×ˢ ((insert 59 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((142800 : ℚ) / 129623)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((142800 : ℚ) / 129623) - (w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) (C := ({59} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 59 ({13} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 61
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 13 then 3 else if p = 61 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 61
        omega
      · show 3 ≤ D.factorization 13
        rw [hexpD 13 (haqD 13 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 13 ^ D'.factorization 13 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 13 ^ D'.factorization 13 ≤ 13 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((147560 : ℚ) / 134017) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 13 then 3 else if p = 61 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 61 ({13} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 13 then 3 else if p = 61 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((147560 : ℚ) / 134017) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 342732 ≤ D := by
      have hprodle : (∏ p ∈ (insert 61 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 61 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 61 ({13} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 61 ({13} : Finset ℕ)), p ^ (fun p => if p = 13 then 3 else if p = 61 then 1 else 1) p) = 134017 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 342732 ≤ D := by
        have hED0 : w8Cofactor D 13 * 13 ^ D.factorization 13 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 13)
        have hres0 : 12 * 13 ≤ w8Cofactor D 13 :=
          hres 13 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 13 ^ 3 ≤ 13 ^ D.factorization 13 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 13 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 13) * 13 ^ 3 ≤ w8Cofactor D 13 * 13 ^ D.factorization 13 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 342732 = (12 * 13) * 13 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 61 * 61 ≤ D := by
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 61 * 61 = 61 * (12 * 61) := by ring
          _ ≤ 61 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({61} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 17} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 61)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 17} : Finset ℕ), r) = 3927 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 3 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 7 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 11 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 17 ({61} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 21 ({61} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 33 ({61} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 51 ({61} : Finset ℕ)) = ((14 : ℚ) / 13) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 51 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 77 ({61} : Finset ℕ)) = ((868 : ℚ) / 793) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 77 = ((1 : ℚ) / 793) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(13, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 119 ({61} : Finset ℕ)) = ((868 : ℚ) / 793) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 119 = ((1 : ℚ) / 793) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 119 ≤ x.1 * x.2 ∧ x.1 < 119 ∧ x.2 < 119) = {(13, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 187 ({61} : Finset ℕ)) = ((186 : ℚ) / 169) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 187 = ((1 : ℚ) / 793) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(13, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 231 ({61} : Finset ℕ)) = ((186 : ℚ) / 169) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 231 = ((1 : ℚ) / 793) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(13, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 357 ({61} : Finset ℕ)) = ((186 : ℚ) / 169) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 357 = ((1 : ℚ) / 793) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 357 ≤ x.1 * x.2 ∧ x.1 < 357 ∧ x.2 < 357) = {(13, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 561 ({61} : Finset ℕ)) = ((186 : ℚ) / 169) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 561 = ((1 : ℚ) / 793) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 561 ≤ x.1 * x.2 ∧ x.1 < 561 ∧ x.2 < 561) = {(13, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa 1309 ({61} : Finset ℕ)) = ((186 : ℚ) / 169) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 61 ({13} : Finset ℕ)) 1309 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({13} : Finset ℕ))) ×ˢ ((insert 61 ({13} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1309 ≤ x.1 * x.2 ∧ x.1 < 1309 ∧ x.2 < 1309) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((147560 : ℚ) / 134017)) + (53 : ℚ) / (342732 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309} : Finset ℕ), (s : ℚ) * (((147560 : ℚ) / 134017) - (w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({13} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) (C := ({61} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 61 ({13} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({13} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_qd_30 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = ({17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hqD' : ¬ q ∣ D' := fun h => hqM (dvd_trans h hD'dvdMc)
  have hvq1 : D.factorization q = 1 := by
    rw [hDeq, w20_exp_mul_prime_left hq hD'0]
    simp [w20_exp_eq_zero_of_not_dvd hq hqD']
  have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
    intro s hs
    rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  have hcofDq : w8Cofactor D q = D' := by
    unfold w8Cofactor
    rw [hvq1, pow_one, hDeq]
    exact Nat.mul_div_cancel_left D' hq.pos
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 5
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((1842 : ℚ) / 1445) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 5 then 1 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1842 : ℚ) / 1445) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 58956 ≤ D := by
      have hprodle : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 5 ({17} : Finset ℕ)), p ^ (fun p => if p = 5 then 1 else if p = 17 then 2 else 1) p) = 1445 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 5 * 5 ≤ D := by
        have hresq : 12 * 5 ≤ D' := by
          have h1 := hres 5 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 5 * 5 = 5 * (12 * 5) := by ring
          _ ≤ 5 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({5} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 5)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 3 ({5} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 7 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 11 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 13 ({5} : Finset ℕ)) = ((6 : ℚ) / 5) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 21 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 21 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 33 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 39 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 39 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 77 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 85) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(5, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 91 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 91 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 143 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 143 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 231 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 231 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa 273 ({5} : Finset ℕ)) = ((108 : ℚ) / 85) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 5 ({17} : Finset ℕ)) 273 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 5 ({17} : Finset ℕ))) ×ˢ ((insert 5 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((1842 : ℚ) / 1445)) + (53 : ℚ) / (58956 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273} : Finset ℕ), (s : ℚ) * (((1842 : ℚ) / 1445) - (w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 5) (C := ({5} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 5 ({17} : Finset ℕ)) (w20Kappa s ({5} : Finset ℕ)) - w20Cross2 (insert 5 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 19
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 19
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((6140 : ℚ) / 5491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 19 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((6140 : ℚ) / 5491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 58956 ≤ D := by
      have hprodle : (∏ p ∈ (insert 19 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 2 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 19 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 19 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 2 else if p = 19 then 1 else 1) p) = 5491 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 19 * 19 ≤ D := by
        have hresq : 12 * 19 ≤ D' := by
          have h1 := hres 19 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 19 * 19 = 19 * (12 * 19) := by ring
          _ ≤ 19 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({19} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 19)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 3 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 7 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 11 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 13 ({19} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 21 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 21 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 33 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 39 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 39 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 77 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 91 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 143 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 231 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa 273 ({19} : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 19 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show (((insert 19 ({17} : Finset ℕ))) ×ˢ ((insert 19 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((6140 : ℚ) / 5491)) + (53 : ℚ) / (58956 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273} : Finset ℕ), (s : ℚ) * (((6140 : ℚ) / 5491) - (w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 19) (C := ({19} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 19 ({17} : Finset ℕ)) (w20Kappa s ({19} : Finset ℕ)) - w20Cross2 (insert 19 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 23
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 23
        omega
      · show 2 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((7368 : ℚ) / 6647) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 23 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((7368 : ℚ) / 6647) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 58956 ≤ D := by
      have hprodle : (∏ p ∈ (insert 23 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 2 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 23 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 23 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 2 else if p = 23 then 1 else 1) p) = 6647 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 58956 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 2 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 2 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 58956 = (12 * 17) * 17 ^ 2 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 23 * 23 ≤ D := by
        have hresq : 12 * 23 ≤ D' := by
          have h1 := hres 23 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 23 * 23 = 23 * (12 * 23) := by ring
          _ ≤ 23 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({23} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 23)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 3 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 7 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 11 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 13 ({23} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 21 ({23} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 33 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 39 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 39 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 77 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 91 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 143 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 231 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa 273 ({23} : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 23 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show (((insert 23 ({17} : Finset ℕ))) ×ˢ ((insert 23 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((7368 : ℚ) / 6647)) + (53 : ℚ) / (58956 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273} : Finset ℕ), (s : ℚ) * (((7368 : ℚ) / 6647) - (w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 23) (C := ({23} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 23 ({17} : Finset ℕ)) (w20Kappa s ({23} : Finset ℕ)) - w20Cross2 (insert 23 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 29
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((5400 : ℚ) / 4913) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 29 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5400 : ℚ) / 4913) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 29 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 29 then 1 else 1) p) = 142477 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 29 * 29 ≤ D := by
        have hresq : 12 * 29 ≤ D' := by
          have h1 := hres 29 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 29 * 29 = 29 * (12 * 29) := by ring
          _ ≤ 29 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({29} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 29)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 3 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 7 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 11 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 13 ({29} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 21 ({29} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 33 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 39 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 39 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 77 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 91 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 143 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 231 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 273 ({29} : Finset ℕ)) = ((540 : ℚ) / 493) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 429 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 493) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 29)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 1001 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa 3003 ({29} : Finset ℕ)) = ((9210 : ℚ) / 8381) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 29 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 29 ({17} : Finset ℕ))) ×ˢ ((insert 29 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5400 : ℚ) / 4913)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((5400 : ℚ) / 4913) - (w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 29) (C := ({29} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 29 ({17} : Finset ℕ)) (w20Kappa s ({29} : Finset ℕ)) - w20Cross2 (insert 29 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 31
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 31 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 31
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((167040 : ℚ) / 152303) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 31 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 31 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 31 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((167040 : ℚ) / 152303) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 31 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 31 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 31 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 31 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 31 then 1 else 1) p) = 152303 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 31 * 31 ≤ D := by
        have hresq : 12 * 31 ≤ D' := by
          have h1 := hres 31 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 31 * 31 = 31 * (12 * 31) := by ring
          _ ≤ 31 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({31} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 31)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 3 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 7 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 11 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 13 ({31} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 21 ({31} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 33 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 33 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 39 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 39 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 77 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 91 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 143 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 231 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 273 ({31} : Finset ℕ)) = ((576 : ℚ) / 527) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 429 ({31} : Finset ℕ)) = ((9824 : ℚ) / 8959) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 527) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 31)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 1001 ({31} : Finset ℕ)) = ((9824 : ℚ) / 8959) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa 3003 ({31} : Finset ℕ)) = ((9824 : ℚ) / 8959) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 31 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 31 ({17} : Finset ℕ))) ×ˢ ((insert 31 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((167040 : ℚ) / 152303)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((167040 : ℚ) / 152303) - (w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 31) (C := ({31} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 31 ({17} : Finset ℕ)) (w20Kappa s ({31} : Finset ℕ)) - w20Cross2 (insert 31 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 37
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 37 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 37
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((198360 : ℚ) / 181781) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 37 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 37 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 37 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((198360 : ℚ) / 181781) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 37 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 37 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 37 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 37 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 37 then 1 else 1) p) = 181781 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 37 * 37 ≤ D := by
        have hresq : 12 * 37 ≤ D' := by
          have h1 := hres 37 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 37 * 37 = 37 * (12 * 37) := by ring
          _ ≤ 37 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({37} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 37)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 3 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 7 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 11 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 13 ({37} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 21 ({37} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 33 ({37} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 39 ({37} : Finset ℕ)) = ((684 : ℚ) / 629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 39 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 77 ({37} : Finset ℕ)) = ((684 : ℚ) / 629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 91 ({37} : Finset ℕ)) = ((684 : ℚ) / 629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 143 ({37} : Finset ℕ)) = ((684 : ℚ) / 629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 231 ({37} : Finset ℕ)) = ((684 : ℚ) / 629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 273 ({37} : Finset ℕ)) = ((684 : ℚ) / 629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 429 ({37} : Finset ℕ)) = ((11666 : ℚ) / 10693) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 629) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 37)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 1001 ({37} : Finset ℕ)) = ((11666 : ℚ) / 10693) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa 3003 ({37} : Finset ℕ)) = ((11666 : ℚ) / 10693) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 37 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 37 ({17} : Finset ℕ))) ×ˢ ((insert 37 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((198360 : ℚ) / 181781)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((198360 : ℚ) / 181781) - (w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 37) (C := ({37} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 37 ({17} : Finset ℕ)) (w20Kappa s ({37} : Finset ℕ)) - w20Cross2 (insert 37 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 41
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 41 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 41
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((219240 : ℚ) / 201433) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 41 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 41 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 41 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((219240 : ℚ) / 201433) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 41 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 41 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 41 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 41 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 41 then 1 else 1) p) = 201433 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 41 * 41 ≤ D := by
        have hresq : 12 * 41 ≤ D' := by
          have h1 := hres 41 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 41 * 41 = 41 * (12 * 41) := by ring
          _ ≤ 41 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({41} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 41)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 3 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 7 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 11 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 13 ({41} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 21 ({41} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 33 ({41} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 39 ({41} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 77 ({41} : Finset ℕ)) = ((756 : ℚ) / 697) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 697) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 91 ({41} : Finset ℕ)) = ((756 : ℚ) / 697) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 697) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 143 ({41} : Finset ℕ)) = ((756 : ℚ) / 697) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 697) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 231 ({41} : Finset ℕ)) = ((756 : ℚ) / 697) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 697) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 273 ({41} : Finset ℕ)) = ((756 : ℚ) / 697) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 697) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 429 ({41} : Finset ℕ)) = ((12894 : ℚ) / 11849) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 697) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 41)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 1001 ({41} : Finset ℕ)) = ((12894 : ℚ) / 11849) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa 3003 ({41} : Finset ℕ)) = ((12894 : ℚ) / 11849) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 41 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 41 ({17} : Finset ℕ))) ×ˢ ((insert 41 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((219240 : ℚ) / 201433)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((219240 : ℚ) / 201433) - (w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 41) (C := ({41} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 41 ({17} : Finset ℕ)) (w20Kappa s ({41} : Finset ℕ)) - w20Cross2 (insert 41 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 43
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 43 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 43
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((229680 : ℚ) / 211259) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 43 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 43 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 43 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((229680 : ℚ) / 211259) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 43 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 43 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 43 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 43 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 43 then 1 else 1) p) = 211259 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 43 * 43 ≤ D := by
        have hresq : 12 * 43 ≤ D' := by
          have h1 := hres 43 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 43 * 43 = 43 * (12 * 43) := by ring
          _ ≤ 43 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({43} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 43)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 3 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 7 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 11 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 13 ({43} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 21 ({43} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 33 ({43} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 39 ({43} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 77 ({43} : Finset ℕ)) = ((792 : ℚ) / 731) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 731) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 91 ({43} : Finset ℕ)) = ((792 : ℚ) / 731) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 731) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 143 ({43} : Finset ℕ)) = ((792 : ℚ) / 731) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 731) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 231 ({43} : Finset ℕ)) = ((792 : ℚ) / 731) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 731) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 273 ({43} : Finset ℕ)) = ((792 : ℚ) / 731) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 731) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 429 ({43} : Finset ℕ)) = ((13508 : ℚ) / 12427) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 731) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 43)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 1001 ({43} : Finset ℕ)) = ((13508 : ℚ) / 12427) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa 3003 ({43} : Finset ℕ)) = ((13508 : ℚ) / 12427) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 43 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 43 ({17} : Finset ℕ))) ×ˢ ((insert 43 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((229680 : ℚ) / 211259)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((229680 : ℚ) / 211259) - (w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 43) (C := ({43} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 43 ({17} : Finset ℕ)) (w20Kappa s ({43} : Finset ℕ)) - w20Cross2 (insert 43 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 47
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 47 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 47
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((250560 : ℚ) / 230911) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 47 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 47 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 47 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((250560 : ℚ) / 230911) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 47 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 47 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 47 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 47 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 47 then 1 else 1) p) = 230911 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 47 * 47 ≤ D := by
        have hresq : 12 * 47 ≤ D' := by
          have h1 := hres 47 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 47 * 47 = 47 * (12 * 47) := by ring
          _ ≤ 47 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({47} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 47)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 3 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 7 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 11 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 13 ({47} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 21 ({47} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 33 ({47} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 39 ({47} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 77 ({47} : Finset ℕ)) = ((864 : ℚ) / 799) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 799) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 91 ({47} : Finset ℕ)) = ((864 : ℚ) / 799) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 799) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 143 ({47} : Finset ℕ)) = ((864 : ℚ) / 799) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 799) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 231 ({47} : Finset ℕ)) = ((864 : ℚ) / 799) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 799) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 273 ({47} : Finset ℕ)) = ((864 : ℚ) / 799) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 799) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 429 ({47} : Finset ℕ)) = ((14736 : ℚ) / 13583) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 799) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 47)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 1001 ({47} : Finset ℕ)) = ((14736 : ℚ) / 13583) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa 3003 ({47} : Finset ℕ)) = ((14736 : ℚ) / 13583) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 47 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 47 ({17} : Finset ℕ))) ×ˢ ((insert 47 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((250560 : ℚ) / 230911)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((250560 : ℚ) / 230911) - (w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 47) (C := ({47} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 47 ({17} : Finset ℕ)) (w20Kappa s ({47} : Finset ℕ)) - w20Cross2 (insert 47 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 53
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 53 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 53
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((281880 : ℚ) / 260389) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 53 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 53 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 53 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((281880 : ℚ) / 260389) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 53 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 53 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 53 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 53 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 53 then 1 else 1) p) = 260389 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 53 * 53 ≤ D := by
        have hresq : 12 * 53 ≤ D' := by
          have h1 := hres 53 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 53 * 53 = 53 * (12 * 53) := by ring
          _ ≤ 53 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({53} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 53)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 3 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 7 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 11 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 13 ({53} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 21 ({53} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 33 ({53} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 39 ({53} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 77 ({53} : Finset ℕ)) = ((972 : ℚ) / 901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 901) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 91 ({53} : Finset ℕ)) = ((972 : ℚ) / 901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 901) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 143 ({53} : Finset ℕ)) = ((972 : ℚ) / 901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 901) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 231 ({53} : Finset ℕ)) = ((972 : ℚ) / 901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 901) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 273 ({53} : Finset ℕ)) = ((972 : ℚ) / 901) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 901) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 429 ({53} : Finset ℕ)) = ((16578 : ℚ) / 15317) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 901) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 53)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 1001 ({53} : Finset ℕ)) = ((16578 : ℚ) / 15317) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 1001 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa 3003 ({53} : Finset ℕ)) = ((16578 : ℚ) / 15317) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 53 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 53 ({17} : Finset ℕ))) ×ˢ ((insert 53 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((281880 : ℚ) / 260389)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((281880 : ℚ) / 260389) - (w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 53) (C := ({53} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 53 ({17} : Finset ℕ)) (w20Kappa s ({53} : Finset ℕ)) - w20Cross2 (insert 53 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 59
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 59 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 59
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((313200 : ℚ) / 289867) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 59 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 59 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 59 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((313200 : ℚ) / 289867) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 59 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 59 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 59 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 59 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 59 then 1 else 1) p) = 289867 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 59 * 59 ≤ D := by
        have hresq : 12 * 59 ≤ D' := by
          have h1 := hres 59 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 59 * 59 = 59 * (12 * 59) := by ring
          _ ≤ 59 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({59} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 59)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 3 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 7 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 11 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 13 ({59} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 21 ({59} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 33 ({59} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 39 ({59} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 77 ({59} : Finset ℕ)) = ((1080 : ℚ) / 1003) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 91 ({59} : Finset ℕ)) = ((1080 : ℚ) / 1003) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 143 ({59} : Finset ℕ)) = ((1080 : ℚ) / 1003) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 231 ({59} : Finset ℕ)) = ((1080 : ℚ) / 1003) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 273 ({59} : Finset ℕ)) = ((1080 : ℚ) / 1003) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 429 ({59} : Finset ℕ)) = ((18420 : ℚ) / 17051) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 1001 ({59} : Finset ℕ)) = ((18420 : ℚ) / 17051) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 1001 = ((1 : ℚ) / 1003) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = {(17, 59)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa 3003 ({59} : Finset ℕ)) = ((18420 : ℚ) / 17051) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 59 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 59 ({17} : Finset ℕ))) ×ˢ ((insert 59 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((313200 : ℚ) / 289867)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((313200 : ℚ) / 289867) - (w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 59) (C := ({59} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 59 ({17} : Finset ℕ)) (w20Kappa s ({59} : Finset ℕ)) - w20Cross2 (insert 59 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN
  · -- q = 61
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 3 else if p = 61 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 1 ≤ D.factorization 61
        omega
      · show 3 ≤ D.factorization 17
        rw [hexpD 17 (haqD 17 (by decide))]
        by_contra hvlt
        push_neg at hvlt
        have hDeqD' : D' = 17 ^ D'.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D') hD'0
          rw [hSeq] at h
          simp only [Finset.prod_singleton] at h
          exact h
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        rw [hDeqD'] at hresq
        have hpow : 17 ^ D'.factorization 17 ≤ 17 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresq
        omega
    have ht : ((323640 : ℚ) / 299693) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 3 else if p = 61 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ (insert 61 ({17} : Finset ℕ)), ∑ k ∈ Finset.range ((fun p => if p = 17 then 3 else if p = 61 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((323640 : ℚ) / 299693) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 1002252 ≤ D := by
      have hprodle : (∏ p ∈ (insert 61 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 61 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ (insert 61 ({17} : Finset ℕ)), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ (insert 61 ({17} : Finset ℕ)), p ^ (fun p => if p = 17 then 3 else if p = 61 then 1 else 1) p) = 299693 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 1002252 ≤ D := by
        have hED0 : w8Cofactor D 17 * 17 ^ D.factorization 17 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 17)
        have hres0 : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 17 ^ 3 ≤ 17 ^ D.factorization 17 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 17 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 17) * 17 ^ 3 ≤ w8Cofactor D 17 * 17 ^ D.factorization 17 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 1002252 = (12 * 17) * 17 ^ 3 := by norm_num
          _ ≤ D := hge
      have h12q : 12 * 61 * 61 ≤ D := by
        have hresq : 12 * 61 ≤ D' := by
          have h1 := hres 61 (by norm_num) ⟨D', hDeq⟩
          rwa [hcofDq] at h1
        calc 12 * 61 * 61 = 61 * (12 * 61) := by ring
          _ ≤ 61 * D' := mul_le_mul_of_nonneg_left hresq (Nat.zero_le _)
          _ = D := hDeq.symm
      omega
    have hCfacts : ∀ p ∈ ({61} : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      fin_cases hp
      · omega
    have hmissD' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D' := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hD'0⟩) (by rw [hSeq]; decide)
    have hmissD : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact hmissD' _ (by decide) ((show Nat.Prime _ from by norm_num).dvd_mul.mp (hDeq ▸ hd) |>.resolve_left (by norm_num))
    have h0D' : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), D'.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD' r hr)
    have hprimeM : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 7, 11, 13} : Finset ℕ), 1 ≤ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleA] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) ∣ (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) / D := by
      rw [hDeq, w19_div_eq_qd (by norm_num : Nat.Prime 61)]
      exact w19_prod_missing_dvd hD'dvdMc (by positivity) hD'0 hprimeM h1Mc h0D'
    have hA : ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ) ⊆ (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), r) = 3003 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 3 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 7 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 7 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 7 ≤ x.1 * x.2 ∧ x.1 < 7 ∧ x.2 < 7) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 11 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 13 ({61} : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 13 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 13 ≤ x.1 * x.2 ∧ x.1 < 13 ∧ x.2 < 13) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 21 ({61} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 21 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 21 ≤ x.1 * x.2 ∧ x.1 < 21 ∧ x.2 < 21) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 33 ({61} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 33 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 39 ({61} : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 39 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 39 ≤ x.1 * x.2 ∧ x.1 < 39 ∧ x.2 < 39) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF7 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 77 ({61} : Finset ℕ)) = ((1116 : ℚ) / 1037) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX7 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 77 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 77 ≤ x.1 * x.2 ∧ x.1 < 77 ∧ x.2 < 77) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF8 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 91 ({61} : Finset ℕ)) = ((1116 : ℚ) / 1037) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX8 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 91 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 91 ≤ x.1 * x.2 ∧ x.1 < 91 ∧ x.2 < 91) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF9 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 143 ({61} : Finset ℕ)) = ((1116 : ℚ) / 1037) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX9 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 143 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 143 ≤ x.1 * x.2 ∧ x.1 < 143 ∧ x.2 < 143) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF10 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 231 ({61} : Finset ℕ)) = ((1116 : ℚ) / 1037) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX10 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 231 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 231 ≤ x.1 * x.2 ∧ x.1 < 231 ∧ x.2 < 231) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF11 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 273 ({61} : Finset ℕ)) = ((1116 : ℚ) / 1037) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX11 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 273 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 273 ≤ x.1 * x.2 ∧ x.1 < 273 ∧ x.2 < 273) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF12 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 429 ({61} : Finset ℕ)) = ((19034 : ℚ) / 17629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX12 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 429 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 429 ≤ x.1 * x.2 ∧ x.1 < 429 ∧ x.2 < 429) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF13 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 1001 ({61} : Finset ℕ)) = ((19034 : ℚ) / 17629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX13 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 1001 = ((1 : ℚ) / 1037) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 1001 ≤ x.1 * x.2 ∧ x.1 < 1001 ∧ x.2 < 1001) = {(17, 61)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF14 : w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa 3003 ({61} : Finset ℕ)) = ((19034 : ℚ) / 17629) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX14 : w20Cross2 (insert 61 ({17} : Finset ℕ)) 3003 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show (((insert 61 ({17} : Finset ℕ))) ×ˢ ((insert 61 ({17} : Finset ℕ)))).filter (fun x => x.1 < x.2 ∧ 3003 ≤ x.1 * x.2 ∧ x.1 < 3003 ∧ x.2 < 3003) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((323640 : ℚ) / 299693)) + (53 : ℚ) / (1002252 : ℚ) ≤
        ∑ s ∈ ({3, 7, 11, 13, 21, 33, 39, 77, 91, 143, 231, 273, 429, 1001, 3003} : Finset ℕ), (s : ℚ) * (((323640 : ℚ) / 299693) - (w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({17} : Finset ℕ)) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6, hF7, hX7, hF8, hX8, hF9, hX9, hF10, hX10, hF11, hX11, hF12, hX12, hF13, hX13, hF14, hX14]
    have hPsiN := w19_family_bmid (N := 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * 61) (C := ({61} : Finset ℕ)) (Bnd := fun s => w20Fprod (insert 61 ({17} : Finset ℕ)) (w20Kappa s ({61} : Finset ℕ)) - w20Cross2 (insert 61 ({17} : Finset ℕ)) s) (mul_ne_zero (by positivity) (by norm_num)) (by omega) hDdvd hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN

set_option maxHeartbeats 6400000 in
theorem w19_bmidA_qd_31 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D'.primeFactors = (∅ : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  exfalso
  have hD'1 : D' = 1 := by
    by_contra hne
    obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hmem : p ∈ D'.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hD'0⟩
    rw [hSeq] at hmem
    simp at hmem
  rw [hD'1, mul_one] at hDeq
  have hqle := (w19_q_boundsA hqmem).2
  omega

end Erdos470
