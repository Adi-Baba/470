import Erdos470.Cores21
import Mathlib.Tactic

namespace Erdos470



open Finset

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp0 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 11, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hD'ltMc : D' < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d := by
    have h1 : q * D' < q * (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) := by
      rw [← hDeq, Nat.mul_comm q (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d)]
      exact hDlt
    exact (Nat.mul_lt_mul_left hq.pos).mp h1
  have hqPV : q ∉ ({3, 7, 11, 13, 17} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsA] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 7, 11, 13, 17} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleA ha1 hb1 hc1 hd1) hSeq hD'ltMc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
  rcases hpPV with rfl | rfl | rfl | rfl | rfl
  · -- p* = 3, e0 = 77
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 7, 11, 13, 17} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 3 < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 3 := by
      have hqf : q.factorization 3 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 3 (by decide)))]
      have e2 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 3 = (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 3 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 3 (haqD 3 (by decide)), e2]
      exact hplt
    have hdvdE : 7 * 11 ∣ w8Cofactor D 3 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 7 (by decide)) (hfD 11 (by decide))
    have hEne : w8Cofactor D 3 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (77 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 77 ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 255255 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), p) = 51051 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsA hqmem).1
      omega
    have hmargin : (53 : ℚ) ≤ (3 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (255255 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (3 : ℚ) * (D : ℚ) := by positivity
      have h2 : (3 : ℚ) * (D : ℚ) * (1 / (77 : ℚ)) ≤
          (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) := by
      have hQ : ((sigma D + 53 : ℕ) : ℚ) ≤ ((Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 7, e0 = 33
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 7, 11, 13, 17} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 7 < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 7 := by
      have hqf : q.factorization 7 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 7 (by decide)))]
      have e2 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 7 = (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 7 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 7 (haqD 7 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 11 ∣ w8Cofactor D 7 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 11 (by decide))
    have hEne : w8Cofactor D 7 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (33 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 33 ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 7) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 255255 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), p) = 51051 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsA hqmem).1
      omega
    have hmargin : (53 : ℚ) ≤ (7 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (255255 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (7 : ℚ) * (D : ℚ) := by positivity
      have h2 : (7 : ℚ) * (D : ℚ) * (1 / (33 : ℚ)) ≤
          (7 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 7).divisors.filter (fun e => 7 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) := by
      have hQ : ((sigma D + 53 : ℕ) : ℚ) ≤ ((Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 11, e0 = 21
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 7, 11, 13, 17} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 11 < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 11 := by
      have hqf : q.factorization 11 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 11 (by decide)))]
      have e2 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 11 = (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 11 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 11 (haqD 11 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 7 ∣ w8Cofactor D 11 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 7 (by decide))
    have hEne : w8Cofactor D 11 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (21 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 21 ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 255255 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), p) = 51051 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsA hqmem).1
      omega
    have hmargin : (53 : ℚ) ≤ (11 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (255255 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (11 : ℚ) * (D : ℚ) := by positivity
      have h2 : (11 : ℚ) * (D : ℚ) * (1 / (21 : ℚ)) ≤
          (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) := by
      have hQ : ((sigma D + 53 : ℕ) : ℚ) ≤ ((Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 13, e0 = 21
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 7, 11, 13, 17} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 13 < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 13 := by
      have hqf : q.factorization 13 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 13 (by decide)))]
      have e2 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 13 = (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 13 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 13 (haqD 13 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 7 ∣ w8Cofactor D 13 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 7 (by decide))
    have hEne : w8Cofactor D 13 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (21 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 21 ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 13) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 255255 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), p) = 51051 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsA hqmem).1
      omega
    have hmargin : (53 : ℚ) ≤ (13 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (255255 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (13 : ℚ) * (D : ℚ) := by positivity
      have h2 : (13 : ℚ) * (D : ℚ) * (1 / (21 : ℚ)) ≤
          (13 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 13).divisors.filter (fun e => 13 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) := by
      have hQ : ((sigma D + 53 : ℕ) : ℚ) ≤ ((Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 17, e0 = 21
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 7, 11, 13, 17} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 17 < (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 17 := by
      have hqf : q.factorization 17 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 17 (by decide)))]
      have e2 : (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q).factorization 17 = (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d).factorization 17 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 17 (haqD 17 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 7 ∣ w8Cofactor D 17 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 7 (by decide))
    have hEne : w8Cofactor D 17 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (21 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 21 ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 255255 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 7, 11, 13, 17} : Finset ℕ), p) = 51051 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsA hqmem).1
      omega
    have hmargin : (53 : ℚ) ≤ (17 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (255255 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (17 : ℚ) * (D : ℚ) := by positivity
      have h2 : (17 : ℚ) * (D : ℚ) * (1 / (21 : ℚ)) ≤
          (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 53 ≤ Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) := by
      have hQ : ((sigma D + 53 : ℕ) : ℚ) ≤ ((Psi (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp1 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 11, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7, 11, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, vacuous by threshold
    exfalso
    have hprod := w20_prod_f_le_I (D := D) (by omega) (L := fun _ => 1) (by
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1)
    rw [hsuppD0] at hprod
    have ht0 : (((1536 : ℚ) / 715)) ≤ I D := by
      have heval : (∏ p ∈ insert 5 ({3, 7, 11, 13} : Finset ℕ), ∑ k ∈ Finset.range ((fun _ => 1) p + 1), (1 / (p : ℚ)) ^ k) = ((1536 : ℚ) / 715) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    exact w19_window_false_of_t0 (Dmin := max (5 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) (by omega) ht0 (by norm_num) (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hwinle
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0049 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0050 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0051 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0052 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0053 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0054 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0055 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0056 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0057 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0058 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0059 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp2 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 11, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7, 11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0060 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0061 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0062 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0063 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0064 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0065 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0066 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0067 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0068 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0069 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0070 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0071 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp3 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 11} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7, 11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0037 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0038 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0039 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0040 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0041 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0042 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0043 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0044 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0045 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0046 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0047 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0048 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp4 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7, 13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0084 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0085 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0086 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0087 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0088 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0089 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0090 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0091 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0092 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0093 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0094 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0095 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp5 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0072 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0073 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0074 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0075 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0076 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0077 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0078 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0079 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0080 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0081 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0082 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0083 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp6 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0096 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0097 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0098 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0099 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0100 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0101 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0102 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0103 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0104 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0105 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0106 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0107 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp7 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 7} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 7} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0025 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0026 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0027 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0028 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0029 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0030 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0031 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0032 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0033 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0034 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0035 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0036 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp8 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 11, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0132 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0133 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0134 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0135 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0136 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0137 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0138 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0139 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0140 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0141 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0142 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0143 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp9 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 11, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0120 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0121 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0122 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0123 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0124 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0125 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0126 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0127 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0128 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0129 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0130 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0131 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp10 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0144 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0145 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0146 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0147 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0148 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0149 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0150 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0151 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0152 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0153 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0154 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0155 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge




open Finset

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp11 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 11} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0108 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0109 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0110 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0111 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0112 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0113 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0114 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0115 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0116 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0117 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0118 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0119 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp12 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0168 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0169 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0170 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0171 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0172 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0173 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0174 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0175 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0176 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0177 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0178 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0179 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp13 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0156 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0157 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0158 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0159 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0160 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0161 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0162 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0163 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0164 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0165 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0166 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0167 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp14 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0180 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0181 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0182 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0183 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0184 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0185 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0186 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0187 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0188 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0189 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0190 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0191 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp15 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({3} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0013 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0014 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0015 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0016 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0017 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0018 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0019 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0020 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0021 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0022 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0023 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0024 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp16 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 11, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 11, 13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0228 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0229 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0230 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0231 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0232 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0233 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0234 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0235 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0236 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0237 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0238 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0239 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp17 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 11, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 11, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0216 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0217 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0218 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0219 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0220 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0221 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0222 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0223 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0224 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0225 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0226 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0227 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp18 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 11, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0240 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0241 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0242 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0243 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0244 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0245 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0246 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0247 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0248 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0249 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0250 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0251 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp19 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 11} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0204 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0205 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0206 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0207 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0208 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0209 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0210 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0211 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0212 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0213 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0214 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0215 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp20 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0264 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0265 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0266 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0267 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0268 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0269 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0270 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0271 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0272 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0273 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0274 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0275 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp21 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0252 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0253 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0254 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0255 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0256 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0257 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0258 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0259 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0260 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0261 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0262 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0263 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge




open Finset

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp22 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0276 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0277 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0278 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0279 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0280 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0281 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0282 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0283 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0284 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0285 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0286 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0287 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp23 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({7} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({7} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0192 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0193 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0194 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0195 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0196 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0197 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0198 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0199 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0200 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0201 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0202 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({7} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0203 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp24 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({11, 13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (5 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0312 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (19 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0313 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (23 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0314 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (29 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0315 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (31 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0316 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (37 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0317 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (41 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0318 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (43 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0319 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (47 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0320 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (53 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0321 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (59 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0322 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 7
    exact w19_window_slack_of_missing (r := 7) (K := 53) (Dmin := max (61 * ∏ p ∈ ({11, 13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0323 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp25 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({11, 13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0300 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0301 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0302 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0303 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0304 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0305 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0306 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0307 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0308 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0309 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0310 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({11, 13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0311 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp26 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({11, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0324 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0325 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0326 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0327 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0328 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0329 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0330 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0331 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0332 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0333 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0334 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0335 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp27 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({11} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0288 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0289 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0290 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0291 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0292 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0293 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0294 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0295 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0296 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0297 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0298 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0299 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp28 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({13, 17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({13, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (5 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0348 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (19 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0349 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (23 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0350 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (29 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0351 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (31 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0352 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (37 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0353 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (41 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0354 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (43 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0355 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (47 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0356 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (53 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0357 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (59 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0358 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 53) (Dmin := max (61 * ∏ p ∈ ({13, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0359 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp29 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({13} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({13} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0336 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0337 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0338 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0339 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0340 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0341 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0342 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0343 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0344 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0345 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0346 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ ({13} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0347 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp30 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = ({17} : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (5 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0360 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (19 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0361 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (23 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0362 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (29 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0363 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (31 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0364 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (37 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0365 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (41 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0366 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (43 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0367 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (47 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0368 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (53 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0369 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (59 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0370 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 13
    exact w19_window_slack_of_missing (r := 13) (K := 53) (Dmin := max (61 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0371 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowA_supp31 {a b c d q D D' : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hqmem : q ∈ w12QsA)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d) (hDdvd : D ∣ 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q)
    (hDlt : D < 3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 52)
    (hSeq : D'.primeFactors = (∅ : Finset ℕ)) :
    ((53 : ℤ) + 24) ≤ slack (3 * 7 ^ a * 11 ^ b * 13 ^ c * 17 ^ d * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q (∅ : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (5 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0001 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 19, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (19 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0002 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 23, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (23 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0003 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (29 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0004 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 31, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (31 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0005 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 37, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (37 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0006 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 41, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (41 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0007 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 43, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (43 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0008 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 47, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (47 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0009 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 53, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (53 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0010 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 59, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (59 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0011 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 61, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 53) (Dmin := max (61 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleA]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_A_0012 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge




open Finset

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp0 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 17, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hD'ltMc : D' < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e := by
    have h1 : q * D' < q * (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
      rw [← hDeq, Nat.mul_comm q (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e)]
      exact hDlt
    exact (Nat.mul_lt_mul_left hq.pos).mp h1
  have hqPV : q ∉ ({3, 11, 17, 19, 23} : Finset ℕ) := by
    intro hmem
    have hqmem2 := hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [w12QsB] at hqmem2 <;> norm_num at hqmem2
  have haqD : ∀ r ∈ ({3, 11, 17, 19, 23} : Finset ℕ), r ≠ q := by
    intro r hr h
    exact hqPV (h ▸ hr)
  obtain ⟨p, hpPV, hplt⟩ := w19_exists_lt_of_lt hD'dvdMc (by positivity) hD'0 (w19_supp_tupleB ha3 hb1 hc1 hd1 he1) hSeq hD'ltMc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
  rcases hpPV with rfl | rfl | rfl | rfl | rfl
  · -- p* = 3, e0 = 187
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 11, 17, 19, 23} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 3 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 3 := by
      have hqf : q.factorization 3 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 3 (by decide)))]
      have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 3 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 3 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 3 (haqD 3 (by decide)), e2]
      exact hplt
    have hdvdE : 11 * 17 ∣ w8Cofactor D 3 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 11 (by decide)) (hfD 17 (by decide))
    have hEne : w8Cofactor D 3 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (187 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 187 ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 3) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 1225785 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p) = 245157 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsB hqmem).1
      omega
    have hmargin : (51 : ℚ) ≤ (3 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (1225785 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (3 : ℚ) * (D : ℚ) := by positivity
      have h2 : (3 : ℚ) * (D : ℚ) * (1 / (187 : ℚ)) ≤
          (3 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 3).divisors.filter (fun e => 3 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) := by
      have hQ : ((sigma D + 51 : ℕ) : ℚ) ≤ ((Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 11, e0 = 51
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 11, 17, 19, 23} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 11 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 11 := by
      have hqf : q.factorization 11 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 11 (by decide)))]
      have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 11 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 11 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 11 (haqD 11 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 17 ∣ w8Cofactor D 11 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 17 (by decide))
    have hEne : w8Cofactor D 11 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (51 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 51 ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 11) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 1225785 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p) = 245157 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsB hqmem).1
      omega
    have hmargin : (51 : ℚ) ≤ (11 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (1225785 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (11 : ℚ) * (D : ℚ) := by positivity
      have h2 : (11 : ℚ) * (D : ℚ) * (1 / (51 : ℚ)) ≤
          (11 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 11).divisors.filter (fun e => 11 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) := by
      have hQ : ((sigma D + 51 : ℕ) : ℚ) ≤ ((Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 17, e0 = 33
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 11, 17, 19, 23} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 17 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 17 := by
      have hqf : q.factorization 17 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 17 (by decide)))]
      have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 17 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 17 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 17 (haqD 17 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 11 ∣ w8Cofactor D 17 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 11 (by decide))
    have hEne : w8Cofactor D 17 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (33 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 33 ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 17) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 1225785 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p) = 245157 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsB hqmem).1
      omega
    have hmargin : (51 : ℚ) ≤ (17 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (1225785 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (17 : ℚ) * (D : ℚ) := by positivity
      have h2 : (17 : ℚ) * (D : ℚ) * (1 / (33 : ℚ)) ≤
          (17 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 17).divisors.filter (fun e => 17 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) := by
      have hQ : ((sigma D + 51 : ℕ) : ℚ) ≤ ((Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 19, e0 = 33
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 11, 17, 19, 23} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 19 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 19 := by
      have hqf : q.factorization 19 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 19 (by decide)))]
      have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 19 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 19 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 19 (haqD 19 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 11 ∣ w8Cofactor D 19 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 11 (by decide))
    have hEne : w8Cofactor D 19 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (33 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 33 ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 19) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 1225785 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p) = 245157 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsB hqmem).1
      omega
    have hmargin : (51 : ℚ) ≤ (19 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (1225785 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (19 : ℚ) * (D : ℚ) := by positivity
      have h2 : (19 : ℚ) * (D : ℚ) * (1 / (33 : ℚ)) ≤
          (19 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 19).divisors.filter (fun e => 19 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) := by
      have hQ : ((sigma D + 51 : ℕ) : ℚ) ≤ ((Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge
  · -- p* = 23, e0 = 33
    have hexpD : ∀ s : ℕ, s ≠ q → D.factorization s = D'.factorization s := by
      intro s hs
      rw [hDeq, w20_exp_mul_prime_left hq hD'0, if_neg (fun h => hs h.symm), zero_add]
    have hfD : ∀ s ∈ ({3, 11, 17, 19, 23} : Finset ℕ), 1 ≤ D.factorization s := by
      intro s hs
      rw [hexpD s (haqD s hs)]
      have hmem : s ∈ D'.primeFactors := hSeq.symm ▸ hs
      exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hD'0 (Nat.mem_primeFactors.mp hmem).2.1
    have hlt : D.factorization 23 < (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 23 := by
      have hqf : q.factorization 23 = 0 := by
        rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm (haqD 23 (by decide)))]
      have e2 : (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q).factorization 23 = (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e).factorization 23 := by
        rw [Nat.factorization_mul (by positivity) hq.ne_zero, Finsupp.add_apply, hqf, add_zero]
      rw [hexpD 23 (haqD 23 (by decide)), e2]
      exact hplt
    have hdvdE : 3 * 11 ∣ w8Cofactor D 23 :=
      w19_dvd_cofactor_of_dvd_mul (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hfD 3 (by decide)) (hfD 11 (by decide))
    have hEne : w8Cofactor D 23 ≠ 0 := w19_cofactor_ne (by norm_num) (by omega)
    have hsumge : (1 : ℚ) / (33 : ℚ) ≤
        ∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ) := by
      have hmem : 33 ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e) := by
        rw [Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvdE, hEne⟩, by norm_num⟩
      exact Finset.single_le_sum (f := fun e : ℕ => (1 : ℚ) / (e : ℚ)) (fun e _ => div_nonneg (by norm_num) (Nat.cast_nonneg e)) hmem
    have hexc := w19_excess_at_of_lt (p := 23) (by norm_num) (mul_ne_zero (by positivity) hq.ne_zero) (by omega) hDdvd hlt
    have hDminN : 1225785 ≤ D := by
      have h1 := w19_dmin_le hDeq hD'0 hSeq h276
      rw [show (∏ p ∈ ({3, 11, 17, 19, 23} : Finset ℕ), p) = 245157 from by norm_num [Finset.prod_insert, Finset.prod_singleton]] at h1
      have hq5 : 5 ≤ q := (w19_q_boundsB hqmem).1
      omega
    have hmargin : (51 : ℚ) ≤ (23 : ℚ) * (D : ℚ) *
        (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ)) := by
      have hDQ : (1225785 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hDminN
      have hnn : (0 : ℚ) ≤ (23 : ℚ) * (D : ℚ) := by positivity
      have h2 : (23 : ℚ) * (D : ℚ) * (1 / (33 : ℚ)) ≤
          (23 : ℚ) * (D : ℚ) * (∑ e ∈ (w8Cofactor D 23).divisors.filter (fun e => 23 ≤ e), (1 : ℚ) / (e : ℚ)) :=
        mul_le_mul_of_nonneg_left hsumge hnn
      linarith [h2, hDQ]
    have hPsiN : sigma D + 51 ≤ Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) := by
      have hQ : ((sigma D + 51 : ℕ) : ℚ) ≤ ((Psi (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (D + 1) : ℕ) : ℚ) := by
        push_cast
        linarith [hexc, hmargin]
      exact_mod_cast hQ
    exact w19_slack_ge_of_psi_ge hPsiN hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp1 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 17, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0017 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0018 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0019 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0020 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp2 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 17, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0021 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0022 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0023 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0024 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp3 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0013 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0014 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0015 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0016 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp4 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0029 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0030 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0031 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0032 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp5 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0025 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0026 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0027 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0028 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp6 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0033 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0034 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0035 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0036 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp7 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 11} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0009 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0010 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0011 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0012 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp8 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 17, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0045 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0046 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0047 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0048 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp9 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 17, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0041 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0042 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0043 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0044 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp10 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 17, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0049 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0050 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0051 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0052 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp11 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0037 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0038 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0039 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0040 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp12 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0057 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0058 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0059 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0060 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp13 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0053 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0054 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0055 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0056 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp14 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0061 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0062 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0063 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0064 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp15 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({3} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({3} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0005 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0006 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0007 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({3} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0008 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge




open Finset

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp16 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 17, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0077 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0078 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0079 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 3
    exact w19_window_slack_of_missing (r := 3) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0080 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp17 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 17, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0073 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0074 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0075 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0076 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp18 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 17, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0081 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0082 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0083 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0084 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp19 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0069 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0070 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0071 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0072 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp20 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0089 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0090 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0091 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0092 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp21 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0085 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0086 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0087 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0088 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp22 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0093 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0094 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0095 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0096 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp23 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({11} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({11} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0065 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0066 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0067 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({11} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0068 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp24 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({17, 19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({17, 19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (5 * ∏ p ∈ ({17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0105 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (7 * ∏ p ∈ ({17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0106 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (13 * ∏ p ∈ ({17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0107 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 11
    exact w19_window_slack_of_missing (r := 11) (K := 51) (Dmin := max (29 * ∏ p ∈ ({17, 19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0108 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp25 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({17, 19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({17, 19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0101 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0102 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0103 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({17, 19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0104 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp26 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({17, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({17, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0109 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0110 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0111 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({17, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0112 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp27 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({17} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({17} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0097 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0098 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0099 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({17} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0100 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp28 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({19, 23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({19, 23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (5 * ∏ p ∈ ({19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0117 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (7 * ∏ p ∈ ({19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0118 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (13 * ∏ p ∈ ({19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0119 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 17
    exact w19_window_slack_of_missing (r := 17) (K := 51) (Dmin := max (29 * ∏ p ∈ ({19, 23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0120 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp29 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({19} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({19} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ ({19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0113 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ ({19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0114 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ ({19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0115 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ ({19} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0116 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp30 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = ({23} : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q ({23} : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (5 * ∏ p ∈ ({23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0121 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (7 * ∏ p ∈ ({23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0122 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (13 * ∏ p ∈ ({23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0123 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 19
    exact w19_window_slack_of_missing (r := 19) (K := 51) (Dmin := max (29 * ∏ p ∈ ({23} : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0124 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

set_option maxHeartbeats 6400000 in
theorem w19_windowB_supp31 {a b c d e q D D' : ℕ} (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (he1 : 1 ≤ e)
    (hq : q.Prime) (hqM : ¬ q ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hqmem : q ∈ w12QsB)
    (hDeq : D = q * D') (hD'0 : D' ≠ 0) (hD'dvdMc : D' ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) (hDdvd : D ∣ 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q)
    (hDlt : D < 3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) (h276 : 276 < D) (hge : 2 * D ≤ sigma D)
    (hwinle : sigma D ≤ 2 * D + 50)
    (hSeq : D'.primeFactors = (∅ : Finset ℕ)) :
    ((51 : ℤ) + 24) ≤ slack (3 ^ a * 11 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * q) D := by
  have hD0 : 0 < D := by omega
  have hI2 : (2 : ℚ) ≤ I D := w19_I_ge_two_of_sigma_ge hD0 hge
  have hsuppD : D.primeFactors = insert q D'.primeFactors :=
    w20_suppD_qd hq hDeq hD'0 (by omega)
  have hsuppD0 : D.primeFactors = insert q (∅ : Finset ℕ) := by rw [hsuppD, hSeq]
  have hqmem2 := hqmem
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem2
  rcases hqmem2 with rfl | rfl | rfl | rfl
  · -- q = 5, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (5 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0001 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 7, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (7 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0002 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 13, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (13 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0003 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge
  · -- q = 29, r = 23
    exact w19_window_slack_of_missing (r := 23) (K := 51) (Dmin := max (29 * ∏ p ∈ (∅ : Finset ℕ), p) 277) hq hqM (by positivity) hDeq hD'0 hD'dvdMc hDdvd
      (by norm_num) (by rw [w19_fact_tupleB]; norm_num <;> try omega) (by rw [hSeq]; decide) (by norm_num) hsuppD0 w19B_B_0004 (by norm_num) hI2 (w19_dmin_le hDeq hD'0 hSeq h276) (by norm_num [Finset.prod_insert, Finset.sum_range_succ]) hge

end Erdos470
