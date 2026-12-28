import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_16 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 17, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 17, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((103680 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((103680 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 81719 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 81719 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19, 23} : Finset ℕ)) ×ˢ (({11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((103680 : ℚ) / 81719)) + (51 : ℚ) / (81719 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - (w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((103680 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((103680 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 81719 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 81719 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19, 23} : Finset ℕ)) ×ˢ (({11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((103680 : ℚ) / 81719)) + (51 : ℚ) / (81719 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - (w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((103680 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((103680 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 81719 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 81719 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19, 23} : Finset ℕ)) ×ˢ (({11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((103680 : ℚ) / 81719)) + (51 : ℚ) / (81719 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - (w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((103680 : ℚ) / 81719) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((103680 : ℚ) / 81719) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 81719 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 81719 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3} : Finset ℕ) ⊆ (∏ r ∈ ({3} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3} : Finset ℕ), r) = 3 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19, 23} : Finset ℕ)) ×ˢ (({11, 17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((103680 : ℚ) / 81719)) + (51 : ℚ) / (81719 : ℚ) ≤
        ∑ s ∈ ({3} : Finset ℕ), (s : ℚ) * (((103680 : ℚ) / 81719) - (w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_17 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 17, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 17, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((4320 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4320 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 3553 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 19} : Finset ℕ) 23 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 19} : Finset ℕ) 69 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4320 : ℚ) / 3553)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((4320 : ℚ) / 3553) - (w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((4320 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4320 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 3553 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 19} : Finset ℕ) 23 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 19} : Finset ℕ) 69 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4320 : ℚ) / 3553)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((4320 : ℚ) / 3553) - (w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((4320 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4320 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 3553 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 19} : Finset ℕ) 23 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 19} : Finset ℕ) 69 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4320 : ℚ) / 3553)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((4320 : ℚ) / 3553) - (w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((4320 : ℚ) / 3553) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((4320 : ℚ) / 3553) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 4332 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 19 then 1 else 1) p) = 3553 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 23, 69} : Finset ℕ) ⊆ (∏ r ∈ ({3, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 23} : Finset ℕ), r) = 69 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 19} : Finset ℕ) 23 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((4320 : ℚ) / 3553) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 19} : Finset ℕ) 69 = ((47 : ℚ) / 3553) := by
      unfold w20Cross2
      rw [show ((({11, 17, 19} : Finset ℕ)) ×ˢ (({11, 17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17), (11, 19), (17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((4320 : ℚ) / 3553)) + (51 : ℚ) / (4332 : ℚ) ≤
        ∑ s ∈ ({3, 23, 69} : Finset ℕ), (s : ℚ) * (((4320 : ℚ) / 3553) - (w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_18 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 17, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 17, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5184 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5184 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 4301 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((5184 : ℚ) / 4301) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 23} : Finset ℕ) 57 = ((3 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5184 : ℚ) / 4301)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 4301) - (w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5184 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5184 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 4301 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((5184 : ℚ) / 4301) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 23} : Finset ℕ) 57 = ((3 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5184 : ℚ) / 4301)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 4301) - (w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5184 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5184 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 4301 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((5184 : ℚ) / 4301) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 23} : Finset ℕ) 57 = ((3 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5184 : ℚ) / 4301)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 4301) - (w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5184 : ℚ) / 4301) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5184 : ℚ) / 4301) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 17 then 1 else if p = 23 then 1 else 1) p) = 4301 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 57} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19} : Finset ℕ), r) = 57 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17, 23} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((5184 : ℚ) / 4301) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17, 23} : Finset ℕ) 57 = ((3 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 17, 23} : Finset ℕ)) ×ˢ (({11, 17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17), (11, 23), (17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5184 : ℚ) / 4301)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 19, 57} : Finset ℕ), (s : ℚ) * (((5184 : ℚ) / 4301) - (w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_19 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 17} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 11 ^ D.factorization 11 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((449448 : ℚ) / 384659) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((449448 : ℚ) / 384659) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 384659 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) = 384659 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17} : Finset ℕ) 23 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 17} : Finset ℕ) 57 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 17} : Finset ℕ) 69 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 437 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 17} : Finset ℕ) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 1311 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 17} : Finset ℕ) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((449448 : ℚ) / 384659)) + (51 : ℚ) / (384659 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - (w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 11 ^ D.factorization 11 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((449448 : ℚ) / 384659) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((449448 : ℚ) / 384659) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 384659 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) = 384659 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17} : Finset ℕ) 23 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 17} : Finset ℕ) 57 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 17} : Finset ℕ) 69 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 437 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 17} : Finset ℕ) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 1311 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 17} : Finset ℕ) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((449448 : ℚ) / 384659)) + (51 : ℚ) / (384659 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - (w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 11 ^ D.factorization 11 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((449448 : ℚ) / 384659) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((449448 : ℚ) / 384659) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 384659 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) = 384659 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17} : Finset ℕ) 23 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 17} : Finset ℕ) 57 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 17} : Finset ℕ) 69 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 437 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 17} : Finset ℕ) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 1311 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 17} : Finset ℕ) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((449448 : ℚ) / 384659)) + (51 : ℚ) / (384659 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - (w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 17 ^ D.factorization 17 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 17 ^ D.factorization 17 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 17 ^ D.factorization 17) = 11 ^ D.factorization 11 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((449448 : ℚ) / 384659) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 17 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 17} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((449448 : ℚ) / 384659) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 384659 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 17} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 17 then 2 else 1) p) = 384659 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 19, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 19, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 19, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 19, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ) ⊆ (∏ r ∈ ({3, 19, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 19, 23} : Finset ℕ), r) = 1311 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 17} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 17} : Finset ℕ) 19 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 17} : Finset ℕ) 23 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 17} : Finset ℕ) 57 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((216 : ℚ) / 187) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 17} : Finset ℕ) 69 = ((1 : ℚ) / 187) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 17)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 437 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 17} : Finset ℕ) 437 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 437 ≤ x.1 * x.2 ∧ x.1 < 437 ∧ x.2 < 437) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 17} : Finset ℕ) (w20Kappa 1311 (∅ : Finset ℕ)) = ((40831 : ℚ) / 34969) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 17} : Finset ℕ) 1311 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 17} : Finset ℕ)) ×ˢ (({11, 17} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1311 ≤ x.1 * x.2 ∧ x.1 < 1311 ∧ x.2 < 1311) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((449448 : ℚ) / 384659)) + (51 : ℚ) / (384659 : ℚ) ≤
        ∑ s ∈ ({3, 19, 23, 57, 69, 437, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - (w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 17} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_20 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 4807 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((5760 : ℚ) / 4807) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19, 23} : Finset ℕ) 51 = ((53 : ℚ) / 4807) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 4807)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - (w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 4807 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((5760 : ℚ) / 4807) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19, 23} : Finset ℕ) 51 = ((53 : ℚ) / 4807) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 4807)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - (w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 4807 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((5760 : ℚ) / 4807) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19, 23} : Finset ℕ) 51 = ((53 : ℚ) / 4807) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 4807)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - (w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 11
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((5760 : ℚ) / 4807) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((5760 : ℚ) / 4807) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 6348 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 4807 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 51} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17} : Finset ℕ), r) = 51 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((5760 : ℚ) / 4807) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19, 23} : Finset ℕ) 51 = ((53 : ℚ) / 4807) := by
      unfold w20Cross2
      rw [show ((({11, 19, 23} : Finset ℕ)) ×ˢ (({11, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19), (11, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((5760 : ℚ) / 4807)) + (51 : ℚ) / (6348 : ℚ) ≤
        ∑ s ∈ ({3, 17, 51} : Finset ℕ), (s : ℚ) * (((5760 : ℚ) / 4807) - (w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_21 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 11 ^ D.factorization 11 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((557784 : ℚ) / 480491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((557784 : ℚ) / 480491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 480491 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) = 480491 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 19} : Finset ℕ) 51 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 19} : Finset ℕ) 69 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 391 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 19} : Finset ℕ) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 1173 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 19} : Finset ℕ) 1173 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1173 ≤ x.1 * x.2 ∧ x.1 < 1173 ∧ x.2 < 1173) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((557784 : ℚ) / 480491)) + (51 : ℚ) / (480491 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - (w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 11 ^ D.factorization 11 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((557784 : ℚ) / 480491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((557784 : ℚ) / 480491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 480491 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) = 480491 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 19} : Finset ℕ) 51 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 19} : Finset ℕ) 69 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 391 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 19} : Finset ℕ) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 1173 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 19} : Finset ℕ) 1173 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1173 ≤ x.1 * x.2 ∧ x.1 < 1173 ∧ x.2 < 1173) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((557784 : ℚ) / 480491)) + (51 : ℚ) / (480491 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - (w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 11 ^ D.factorization 11 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((557784 : ℚ) / 480491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((557784 : ℚ) / 480491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 480491 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) = 480491 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 19} : Finset ℕ) 51 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 19} : Finset ℕ) 69 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 391 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 19} : Finset ℕ) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 1173 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 19} : Finset ℕ) 1173 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1173 ≤ x.1 * x.2 ∧ x.1 < 1173 ∧ x.2 < 1173) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((557784 : ℚ) / 480491)) + (51 : ℚ) / (480491 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - (w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 19 ^ D.factorization 19) = 11 ^ D.factorization 11 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((557784 : ℚ) / 480491) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((557784 : ℚ) / 480491) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 480491 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 19} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 19 then 2 else 1) p) = 480491 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 23} : Finset ℕ), r) = 1173 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 19} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 19} : Finset ℕ) 23 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 19} : Finset ℕ) 51 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((240 : ℚ) / 209) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 19} : Finset ℕ) 69 = ((1 : ℚ) / 209) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(11, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 391 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 19} : Finset ℕ) 391 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 391 ≤ x.1 * x.2 ∧ x.1 < 391 ∧ x.2 < 391) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 19} : Finset ℕ) (w20Kappa 1173 (∅ : Finset ℕ)) = ((2667 : ℚ) / 2299) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 19} : Finset ℕ) 1173 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 19} : Finset ℕ)) ×ˢ (({11, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 1173 ≤ x.1 * x.2 ∧ x.1 < 1173 ∧ x.2 < 1173) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((557784 : ℚ) / 480491)) + (51 : ℚ) / (480491 : ℚ) ≤
        ∑ s ∈ ({3, 17, 23, 51, 69, 391, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - (w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_22 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({11, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 11 ^ D.factorization 11 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((809592 : ℚ) / 704099) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((809592 : ℚ) / 704099) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 704099 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) = 704099 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 23} : Finset ℕ) 51 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 23} : Finset ℕ) 57 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 969 (∅ : Finset ℕ)) = ((73549 : ℚ) / 64009) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 23} : Finset ℕ) 969 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 969 ≤ x.1 * x.2 ∧ x.1 < 969 ∧ x.2 < 969) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((809592 : ℚ) / 704099)) + (51 : ℚ) / (704099 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - (w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 11 ^ D.factorization 11 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((809592 : ℚ) / 704099) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((809592 : ℚ) / 704099) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 704099 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) = 704099 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 23} : Finset ℕ) 51 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 23} : Finset ℕ) 57 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 969 (∅ : Finset ℕ)) = ((73549 : ℚ) / 64009) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 23} : Finset ℕ) 969 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 969 ≤ x.1 * x.2 ∧ x.1 < 969 ∧ x.2 < 969) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((809592 : ℚ) / 704099)) + (51 : ℚ) / (704099 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - (w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 11 ^ D.factorization 11 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((809592 : ℚ) / 704099) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((809592 : ℚ) / 704099) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 704099 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) = 704099 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 23} : Finset ℕ) 51 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 23} : Finset ℕ) 57 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 969 (∅ : Finset ℕ)) = ((73549 : ℚ) / 64009) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 23} : Finset ℕ) 969 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 969 ≤ x.1 * x.2 ∧ x.1 < 969 ∧ x.2 < 969) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((809592 : ℚ) / 704099)) + (51 : ℚ) / (704099 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - (w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 3 ≤ D.factorization 11
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 11 ^ D.factorization 11 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (11 ^ D.factorization 11) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 11 ^ D.factorization 11 ≤ 11 ^ (3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 11 ^ D.factorization 11 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 11 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (11 ^ D.factorization 11 * 23 ^ D.factorization 23) = 11 ^ D.factorization 11 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 11 by norm_num))
        have hresb : 12 * 11 ≤ w8Cofactor D 11 :=
          hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((809592 : ℚ) / 704099) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 11 then 3 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({11, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((809592 : ℚ) / 704099) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 704099 ≤ D := by
      have hprodle : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({11, 23} : Finset ℕ), p ^ (fun p => if p = 11 then 3 else if p = 23 then 2 else 1) p) = 704099 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 17, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 17, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 17, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 17, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ) ⊆ (∏ r ∈ ({3, 17, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 17, 19} : Finset ℕ), r) = 969 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({11, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({11, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((12 : ℚ) / 11) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({11, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({11, 23} : Finset ℕ) 51 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((288 : ℚ) / 253) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({11, 23} : Finset ℕ) 57 = ((1 : ℚ) / 253) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(11, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 323 (∅ : Finset ℕ)) = ((3192 : ℚ) / 2783) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({11, 23} : Finset ℕ) 323 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 323 ≤ x.1 * x.2 ∧ x.1 < 323 ∧ x.2 < 323) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF6 : w20Fprod ({11, 23} : Finset ℕ) (w20Kappa 969 (∅ : Finset ℕ)) = ((73549 : ℚ) / 64009) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX6 : w20Cross2 ({11, 23} : Finset ℕ) 969 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({11, 23} : Finset ℕ)) ×ˢ (({11, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 969 ≤ x.1 * x.2 ∧ x.1 < 969 ∧ x.2 < 969) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((809592 : ℚ) / 704099)) + (51 : ℚ) / (704099 : ℚ) ≤
        ∑ s ∈ ({3, 17, 19, 51, 57, 323, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - (w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5, hF6, hX6]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({11, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_23 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({11} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 11 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 11 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_24 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({17, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({17, 19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8640 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8640 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7429 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 7429 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((8640 : ℚ) / 7429) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19, 23} : Finset ℕ) 33 = ((59 : ℚ) / 7429) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8640 : ℚ) / 7429)) + (51 : ℚ) / (7429 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - (w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8640 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8640 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7429 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 7429 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((8640 : ℚ) / 7429) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19, 23} : Finset ℕ) 33 = ((59 : ℚ) / 7429) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8640 : ℚ) / 7429)) + (51 : ℚ) / (7429 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - (w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8640 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8640 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7429 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 7429 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((8640 : ℚ) / 7429) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19, 23} : Finset ℕ) 33 = ((59 : ℚ) / 7429) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8640 : ℚ) / 7429)) + (51 : ℚ) / (7429 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - (w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · show 1 ≤ D.factorization 17
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 19
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
      · show 1 ≤ D.factorization 23
        exact (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).1.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
    have ht : ((8640 : ℚ) / 7429) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((8640 : ℚ) / 7429) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 7429 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 1 else if p = 19 then 1 else if p = 23 then 1 else 1) p) = 7429 := by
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
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 33} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11} : Finset ℕ), r) = 33 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((8640 : ℚ) / 7429) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19, 23} : Finset ℕ) 33 = ((59 : ℚ) / 7429) := by
      unfold w20Cross2
      rw [show ((({17, 19, 23} : Finset ℕ)) ×ˢ (({17, 19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19), (17, 23), (19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((8640 : ℚ) / 7429)) + (51 : ℚ) / (7429 : ℚ) ≤
        ∑ s ∈ ({3, 11, 33} : Finset ℕ), (s : ℚ) * (((8640 : ℚ) / 7429) - (w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_25 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({17, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({17, 19} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 17 ^ D.factorization 17 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((116967 : ℚ) / 104329) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((116967 : ℚ) / 104329) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 104329 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) = 104329 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19} : Finset ℕ) 23 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 19} : Finset ℕ) 33 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 19} : Finset ℕ) 69 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((116967 : ℚ) / 104329)) + (51 : ℚ) / (104329 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - (w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 17 ^ D.factorization 17 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((116967 : ℚ) / 104329) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((116967 : ℚ) / 104329) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 104329 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) = 104329 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19} : Finset ℕ) 23 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 19} : Finset ℕ) 33 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 19} : Finset ℕ) 69 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((116967 : ℚ) / 104329)) + (51 : ℚ) / (104329 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - (w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 17 ^ D.factorization 17 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((116967 : ℚ) / 104329) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((116967 : ℚ) / 104329) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 104329 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) = 104329 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19} : Finset ℕ) 23 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 19} : Finset ℕ) 33 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 19} : Finset ℕ) 69 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((116967 : ℚ) / 104329)) + (51 : ℚ) / (104329 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - (w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 19 ^ D.factorization 19 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 19 ^ D.factorization 19 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 19 ^ D.factorization 19) = 17 ^ D.factorization 17 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((116967 : ℚ) / 104329) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 19 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 19} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((116967 : ℚ) / 104329) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 104329 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 19} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 19 then 2 else 1) p) = 104329 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 82308 ≤ D := by
        have hED0 : w8Cofactor D 19 * 19 ^ D.factorization 19 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 19)
        have hres0 : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 19 ^ 2 ≤ 19 ^ D.factorization 19 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 19 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 19) * 19 ^ 2 ≤ w8Cofactor D 19 * 19 ^ D.factorization 19 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 82308 = (12 * 19) * 19 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 23} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 23} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 23} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 23} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 23, 33, 69, 253} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 23} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 23} : Finset ℕ), r) = 759 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 19} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 19} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 23 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 19} : Finset ℕ) 23 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 23 ≤ x.1 * x.2 ∧ x.1 < 23 ∧ x.2 < 23) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 19} : Finset ℕ) 33 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 69 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 19} : Finset ℕ) 69 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 69 ≤ x.1 * x.2 ∧ x.1 < 69 ∧ x.2 < 69) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 19} : Finset ℕ) (w20Kappa 253 (∅ : Finset ℕ)) = ((360 : ℚ) / 323) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 19} : Finset ℕ) 253 = ((1 : ℚ) / 323) := by
      unfold w20Cross2
      rw [show ((({17, 19} : Finset ℕ)) ×ˢ (({17, 19} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 253 ≤ x.1 * x.2 ∧ x.1 < 253 ∧ x.2 < 253) = {(17, 19)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((116967 : ℚ) / 104329)) + (51 : ℚ) / (104329 : ℚ) ≤
        ∑ s ∈ ({3, 11, 23, 33, 69, 253} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - (w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 19} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_26 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({17, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({17, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 17 ^ D.factorization 17 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((169771 : ℚ) / 152881) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((169771 : ℚ) / 152881) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 152881 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) = 152881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 23} : Finset ℕ) 33 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 23} : Finset ℕ) 57 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((169771 : ℚ) / 152881)) + (51 : ℚ) / (152881 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - (w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 17 ^ D.factorization 17 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((169771 : ℚ) / 152881) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((169771 : ℚ) / 152881) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 152881 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) = 152881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 23} : Finset ℕ) 33 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 23} : Finset ℕ) 57 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((169771 : ℚ) / 152881)) + (51 : ℚ) / (152881 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - (w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 17 ^ D.factorization 17 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((169771 : ℚ) / 152881) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((169771 : ℚ) / 152881) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 152881 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) = 152881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 23} : Finset ℕ) 33 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 23} : Finset ℕ) 57 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((169771 : ℚ) / 152881)) + (51 : ℚ) / (152881 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - (w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 17
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 17 ^ D.factorization 17 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (17 ^ D.factorization 17) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 17 ^ D.factorization 17 ≤ 17 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 17 ^ D.factorization 17 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 17 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (17 ^ D.factorization 17 * 23 ^ D.factorization 23) = 17 ^ D.factorization 17 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 17 by norm_num))
        have hresb : 12 * 17 ≤ w8Cofactor D 17 :=
          hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((169771 : ℚ) / 152881) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 17 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({17, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((169771 : ℚ) / 152881) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 152881 ≤ D := by
      have hprodle : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({17, 23} : Finset ℕ), p ^ (fun p => if p = 17 then 2 else if p = 23 then 2 else 1) p) = 152881 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 19} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 19} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 19} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 19} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 19, 33, 57, 209} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 19} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 19} : Finset ℕ), r) = 627 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({17, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({17, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 19 (∅ : Finset ℕ)) = ((18 : ℚ) / 17) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({17, 23} : Finset ℕ) 19 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 19 ≤ x.1 * x.2 ∧ x.1 < 19 ∧ x.2 < 19) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({17, 23} : Finset ℕ) 33 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 57 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({17, 23} : Finset ℕ) 57 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 57 ≤ x.1 * x.2 ∧ x.1 < 57 ∧ x.2 < 57) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({17, 23} : Finset ℕ) (w20Kappa 209 (∅ : Finset ℕ)) = ((432 : ℚ) / 391) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({17, 23} : Finset ℕ) 209 = ((1 : ℚ) / 391) := by
      unfold w20Cross2
      rw [show ((({17, 23} : Finset ℕ)) ×ˢ (({17, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 209 ≤ x.1 * x.2 ∧ x.1 < 209 ∧ x.2 < 209) = {(17, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((169771 : ℚ) / 152881)) + (51 : ℚ) / (152881 : ℚ) ≤
        ∑ s ∈ ({3, 11, 19, 33, 57, 209} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - (w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({17, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_27 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 17 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 17 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_28 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hcopDq : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
  have hDM : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := hcopDq.dvd_of_dvd_mul_right hDdvd
  have hsuppD0 : D.primeFactors = ({19, 23} : Finset ℕ) := hSeq
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 19 ^ D.factorization 19 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((210693 : ℚ) / 190969) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 19 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((210693 : ℚ) / 190969) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 190969 ≤ D := by
      have hprodle : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) = 190969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({19, 23} : Finset ℕ) 33 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({19, 23} : Finset ℕ) 51 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((210693 : ℚ) / 190969)) + (51 : ℚ) / (190969 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - (w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 5) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 7
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 19 ^ D.factorization 19 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((210693 : ℚ) / 190969) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 19 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((210693 : ℚ) / 190969) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 190969 ≤ D := by
      have hprodle : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) = 190969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({19, 23} : Finset ℕ) 33 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({19, 23} : Finset ℕ) 51 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((210693 : ℚ) / 190969)) + (51 : ℚ) / (190969 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - (w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 7) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 13
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 19 ^ D.factorization 19 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((210693 : ℚ) / 190969) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 19 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((210693 : ℚ) / 190969) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 190969 ≤ D := by
      have hprodle : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) = 190969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({19, 23} : Finset ℕ) 33 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({19, 23} : Finset ℕ) 51 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((210693 : ℚ) / 190969)) + (51 : ℚ) / (190969 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - (w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 13) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2
  · -- q = 29
    have hLv : ∀ p ∈ D.primeFactors, (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p ≤ D.factorization p := by
      intro p hp
      rw [hsuppD0] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show 2 ≤ D.factorization 19
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 23 = 19 ^ D.factorization 19 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 23 ^ D.factorization 23 * (19 ^ D.factorization 19) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 23 by norm_num))
        have hresb : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 19 ^ D.factorization 19 ≤ 19 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
      · show 2 ≤ D.factorization 23
        by_contra hvlt
        push_neg at hvlt
        have hDeqab : D = 19 ^ D.factorization 19 * 23 ^ D.factorization 23 := by
          have h := Nat.prod_primeFactors_pow_factorization (n := D) (by omega)
          rw [hsuppD0] at h
          rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
          exact h
        have hcof : w8Cofactor D 19 = 23 ^ D.factorization 23 := by
          unfold w8Cofactor
          nth_rewrite 1 [hDeqab]
          rw [show (19 ^ D.factorization 19 * 23 ^ D.factorization 23) = 19 ^ D.factorization 19 * (23 ^ D.factorization 23) from by ring]
          exact Nat.mul_div_cancel_left _ (Nat.pow_pos (show (0 : ℕ) < 19 by norm_num))
        have hresb : 12 * 19 ≤ w8Cofactor D 19 :=
          hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hsuppD0]; decide)).2.1
        rw [hcof] at hresb
        have hpow : 23 ^ D.factorization 23 ≤ 23 ^ (2 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hpow hresb
        omega
    have ht : ((210693 : ℚ) / 190969) ≤ I D := by
      have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun p => if p = 19 then 2 else if p = 23 then 2 else 1) hLv
      rw [hsuppD0] at hprod
      have heval : (∏ p ∈ ({19, 23} : Finset ℕ), ∑ k ∈ Finset.range ((fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p + 1), (1 / (p : ℚ)) ^ k) = ((210693 : ℚ) / 190969) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    have hDminN : 190969 ≤ D := by
      have hprodle : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) ≤ D := by
        have hDeq2 : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ D.factorization p) = D := by
          rw [← hsuppD0]
          exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
        rw [← hDeq2]
        apply Finset.prod_le_prod
        · intro p _
          exact Nat.zero_le _
        · intro p hp
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hsuppD0.symm ▸ hp)).pos (hLv p (hsuppD0.symm ▸ hp))
      have hprodnum : (∏ p ∈ ({19, 23} : Finset ℕ), p ^ (fun p => if p = 19 then 2 else if p = 23 then 2 else 1) p) = 190969 := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      rw [hprodnum] at hprodle
      have h12 : 146004 ≤ D := by
        have hED0 : w8Cofactor D 23 * 23 ^ D.factorization 23 = D := by
          unfold w8Cofactor
          exact Nat.div_mul_cancel (Nat.ordProj_dvd D 23)
        have hres0 : 12 * 23 ≤ w8Cofactor D 23 :=
          hres 23 (by norm_num) (Nat.mem_primeFactors.mp (hsuppD0.symm ▸ (by decide))).2.1
        have hpow0 : 23 ^ 2 ≤ 23 ^ D.factorization 23 :=
          Nat.pow_le_pow_right (by norm_num) (hLv 23 (hsuppD0.symm ▸ (by decide)))
        have hge : (12 * 23) * 23 ^ 2 ≤ w8Cofactor D 23 * 23 ^ D.factorization 23 :=
          Nat.mul_le_mul hres0 hpow0
        rw [hED0] at hge
        calc 146004 = (12 * 23) * 23 ^ 2 := by norm_num
          _ ≤ D := hge
      omega
    have hCfacts : ∀ p ∈ (∅ : Finset ℕ), D.factorization p ≤ 1 := by
      intro p hp
      simp at hp
    have hmissD : ∀ r ∈ ({3, 11, 17} : Finset ℕ), ¬ r ∣ D := by
      intro r hr hd
      fin_cases hr <;> exact absurd (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by omega⟩) (by rw [hsuppD0]; decide)
    have h0D : ∀ r ∈ ({3, 11, 17} : Finset ℕ), D.factorization r = 0 := by
      intro r hr
      exact w20_exp_eq_zero_of_not_dvd (by fin_cases hr <;> norm_num) (hmissD r hr)
    have hprimeM : ∀ r ∈ ({3, 11, 17} : Finset ℕ), r.Prime := by
      intro r hr
      fin_cases hr <;> norm_num
    have h1Mc : ∀ r ∈ ({3, 11, 17} : Finset ℕ), 1 ≤ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization r := by
      intro r hr
      fin_cases hr <;> rw [w19_fact_tupleB] <;> simp <;> omega
    have hR0dvd : (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) ∣ (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) / D :=
      w19_prod_missing_dvd hDM (by positivity) (by omega) hprimeM h1Mc h0D
    have hA : ({3, 11, 17, 33, 51, 187} : Finset ℕ) ⊆ (∏ r ∈ ({3, 11, 17} : Finset ℕ), r).divisors.erase 1 := by
      rw [show (∏ r ∈ ({3, 11, 17} : Finset ℕ), r) = 561 from by norm_num [Finset.prod_insert, Finset.prod_singleton]]
      intro s hs
      fin_cases hs <;> exact Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_divisors.mpr ⟨by decide, by norm_num⟩⟩
    have hF0 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 3 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX0 : w20Cross2 ({19, 23} : Finset ℕ) 3 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 3 ≤ x.1 * x.2 ∧ x.1 < 3 ∧ x.2 < 3) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF1 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 11 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX1 : w20Cross2 ({19, 23} : Finset ℕ) 11 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 11 ≤ x.1 * x.2 ∧ x.1 < 11 ∧ x.2 < 11) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF2 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 17 (∅ : Finset ℕ)) = (1 : ℚ) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX2 : w20Cross2 ({19, 23} : Finset ℕ) 17 = (0 : ℚ) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 17 ≤ x.1 * x.2 ∧ x.1 < 17 ∧ x.2 < 17) = (∅ : Finset (ℕ × ℕ)) from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF3 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 33 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX3 : w20Cross2 ({19, 23} : Finset ℕ) 33 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 33 ≤ x.1 * x.2 ∧ x.1 < 33 ∧ x.2 < 33) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF4 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 51 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX4 : w20Cross2 ({19, 23} : Finset ℕ) 51 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 51 ≤ x.1 * x.2 ∧ x.1 < 51 ∧ x.2 < 51) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hF5 : w20Fprod ({19, 23} : Finset ℕ) (w20Kappa 187 (∅ : Finset ℕ)) = ((480 : ℚ) / 437) := by
      norm_num [w20Fprod, w20Kappa, Finset.prod_insert, Finset.sum_range_succ]
    have hX5 : w20Cross2 ({19, 23} : Finset ℕ) 187 = ((1 : ℚ) / 437) := by
      unfold w20Cross2
      rw [show ((({19, 23} : Finset ℕ)) ×ˢ (({19, 23} : Finset ℕ))).filter (fun x => x.1 < x.2 ∧ 187 ≤ x.1 * x.2 ∧ x.1 < 187 ∧ x.2 < 187) = {(19, 23)} from by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    have hcert : (2 - ((210693 : ℚ) / 190969)) + (51 : ℚ) / (190969 : ℚ) ≤
        ∑ s ∈ ({3, 11, 17, 33, 51, 187} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - (w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s)) := by
      norm_num [Finset.sum_insert, Finset.sum_singleton, hF0, hX0, hF1, hX1, hF2, hX2, hF3, hX3, hF4, hX4, hF5, hX5]
    have hPsiN := w19_family_bmid (N := 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (C := (∅ : Finset ℕ)) (Bnd := fun s => w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) - w20Cross2 ({19, 23} : Finset ℕ) s) (by positivity) (by omega) hDM hR0dvd (Finset.prod_pos (fun r hr => by fin_cases hr <;> norm_num))
      (fun p hp hpR0 => w19_not_dvd_of_dvd_prod_missing hp (fun r hr => by fin_cases hr <;> norm_num) hmissD hpR0) hA ht (by norm_num) hDminN hσ2
      (fun s _ => w19_kappa_hyp_gen (by omega) hCfacts) (fun s _ => le_of_eq (by rw [hsuppD0])) hcert
    have hPsiN2 : 2 * D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * 29) (D + 1) :=
      le_trans hPsiN (w19_Psi_le_Psi_mul (by norm_num) hqM (by positivity))
    exact w19_bmid_slack_of_psi_ge hσ2 hPsiN2

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_29 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 19 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 19 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_30 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = ({23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  have hcof1 : w8Cofactor D 23 = 1 := w20_cofactor_singleton (by omega) hSeq (by norm_num)
  have hle := hres 23 (by norm_num) (Nat.mem_primeFactors.mp (by rw [hSeq]; decide)).2.1
  rw [hcof1] at hle
  omega

set_option maxHeartbeats 6400000 in
theorem w19_bmidB_nq_31 {a b c d e q D : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (hqD : ¬ q ∣ D) (h276 : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D)
    (hSeq : D.primeFactors = (∅ : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  exfalso
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, by omega⟩
  rw [hSeq] at hmem
  simp at hmem

end Erdos470
