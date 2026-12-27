import Erdos470.WindowGrid0
import Mathlib.Tactic

namespace Erdos470

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000


theorem w20grid_B_3_11_19_23_q7 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,11,19,23} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((7 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((7 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((7 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((7 : ℕ) : ℚ) * (D' : ℚ) ≤ (((50 : ℕ) : ℚ)))
    (hbig : 100000000 < 7 * D') : False := by
  have hSprime : ∀ p ∈ ({3,11,19,23} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb19 : 1 ≤ D'.factorization 19 :=
    (by norm_num : Nat.Prime 19).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (19 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu119 : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u19 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by linarith [hu119]
  have hlb23 : 1 ≤ D'.factorization 23 :=
    (by norm_num : Nat.Prime 23).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (23 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu123 : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u23 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by linarith [hu123]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((19 : ℕ) : ℚ)) ^ (D'.factorization 19) * (((23 : ℕ) : ℚ)) ^ (D'.factorization 23)))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
      linarith [hnn]
    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
      linarith [hnn]
    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
      linarith [hnn]
    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
    have hcert : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
    linarith [hb1, hmul, hcert]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    by_cases hsp : D'.factorization 3 ≤ 2
    · by_cases hsp : D'.factorization 11 ≤ 1
      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
          linarith [hnn]
        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        by_cases hsp : D'.factorization 19 ≤ 1
        · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
            linarith [hnn]
          have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
            have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
            linarith [h1d]
          have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
            linarith [hnn]
          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
          have hcert : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
          linarith [hb1, hmul, hcert]
        · have hlb19 : 2 ≤ D'.factorization 19 := by omega
          by_cases hsp : D'.factorization 23 ≤ 1
          · by_cases hsp : D'.factorization 11 ≤ 2
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                linarith [h1d]
              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                linarith [hnn]
              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                linarith [h1d]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb11 : 3 ≤ D'.factorization 11 := by omega
              by_cases hsp : D'.factorization 19 ≤ 2
              · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                  linarith [h1d]
                have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                  linarith [hnn]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) := by
                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                  linarith [h1d]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                  linarith [h1d]
                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
                have hcert : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                linarith [hb1, hmul, hcert]
              · have hlb19 : 3 ≤ D'.factorization 19 := by omega
                by_cases hsp : D'.factorization 11 ≤ 3
                · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) := by
                    have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                    linarith [hnn]
                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                    have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
                  have hcert : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                  linarith [hb1, hmul, hcert]
                · have hlb11 : 4 ≤ D'.factorization 11 := by omega
                  have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                    have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                    have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                    have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
                  have hDge : ((20787482133 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                    rw [hDprod]
                    have heq : ((20787482133 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (4) * ((((19 : ℕ) : ℚ)) ^ (3) * (((23 : ℕ) : ℚ)) ^ (1)))) := by norm_num
                    rw [heq]
                    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                  have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((20787482133 : ℕ) : ℚ) :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                  have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((20787482133 : ℕ) : ℚ) < (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmulge : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                  linarith [hb2, hmulge, hcert, hKDle]
          · have hlb23 : 2 ≤ D'.factorization 23 := by omega
            have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
              linarith [h1d]
            have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
              have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
              linarith [h1d]
            have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
              have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
              linarith [h1d]
            have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u3)
            have hDge : ((207965241 : ℕ) : ℚ) ≤ (D' : ℚ) := by
              rw [hDprod]
              have heq : ((207965241 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (2)))) := by norm_num
              rw [heq]
              exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
            have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((207965241 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
            have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((207965241 : ℕ) : ℚ) < (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmulge : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
            linarith [hb2, hmulge, hcert, hKDle]
    · have hlb3 : 3 ≤ D'.factorization 3 := by omega
      have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
        have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
        linarith [h1d]
      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
        have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
        linarith [h1d]
      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
        have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
        linarith [h1d]
      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
      have hDge : ((129789 : ℕ) : ℚ) ≤ (D' : ℚ) := by
        rw [hDprod]
        have heq : ((129789 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((19 : ℕ) : ℚ)) ^ (1) * (((23 : ℕ) : ℚ)) ^ (1)))) := by norm_num
        rw [heq]
        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
      have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((129789 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
      have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((129789 : ℕ) : ℚ) < (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmulge : (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
      linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_B_3_17_19_23_q7 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,17,19,23} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((7 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((7 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((7 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((7 : ℕ) : ℚ) * (D' : ℚ) ≤ (((50 : ℕ) : ℚ)))
    (hbig : 100000000 < 7 * D') : False := by
  have hSprime : ∀ p ∈ ({3,17,19,23} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hlb19 : 1 ≤ D'.factorization 19 :=
    (by norm_num : Nat.Prime 19).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (19 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu119 : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u19 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by linarith [hu119]
  have hlb23 : 1 ≤ D'.factorization 23 :=
    (by norm_num : Nat.Prime 23).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (23 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu123 : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u23 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by linarith [hu123]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((17 : ℕ) : ℚ)) ^ (D'.factorization 17) * ((((19 : ℕ) : ℚ)) ^ (D'.factorization 19) * (((23 : ℕ) : ℚ)) ^ (D'.factorization 23)))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
      linarith [hnn]
    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
      linarith [hnn]
    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
      linarith [hnn]
    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
    have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
    linarith [hb1, hmul, hcert]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    by_cases hsp : D'.factorization 3 ≤ 2
    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
        linarith [hnn]
      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
        linarith [hnn]
      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
        linarith [hnn]
      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * 1))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
      have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb3 : 3 ≤ D'.factorization 3 := by omega
      by_cases hsp : D'.factorization 3 ≤ 3
      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
          linarith [hnn]
        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * (1 * 1))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * (1 * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb3 : 4 ≤ D'.factorization 3 := by omega
        by_cases hsp : D'.factorization 3 ≤ 4
        · by_cases hsp : D'.factorization 17 ≤ 1
          · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
              linarith [hnn]
            have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
              linarith [hnn]
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
            linarith [hb1, hmul, hcert]
          · have hlb17 : 2 ≤ D'.factorization 17 := by omega
            by_cases hsp : D'.factorization 19 ≤ 1
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                linarith [h1d]
              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb19 : 2 ≤ D'.factorization 19 := by omega
              by_cases hsp : D'.factorization 23 ≤ 1
              · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) := by
                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                  linarith [h1d]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                  linarith [hnn]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                  linarith [hnn]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                  linarith [h1d]
                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * (1 * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))
                have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * (1 * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                linarith [hb1, hmul, hcert]
              · have hlb23 : 2 ≤ D'.factorization 23 := by omega
                have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                  linarith [h1d]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                  have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                  linarith [h1d]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                  linarith [h1d]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                  linarith [h1d]
                have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u3)
                have hDge : ((4470393321 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                  rw [hDprod]
                  have heq : ((4470393321 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (4) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (2)))) := by norm_num
                  rw [heq]
                  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((4470393321 : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((4470393321 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                linarith [hb2, hmulge, hcert, hKDle]
        · have hlb3 : 5 ≤ D'.factorization 3 := by omega
          by_cases hsp : D'.factorization 17 ≤ 1
          · by_cases hsp : D'.factorization 19 ≤ 1
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
                linarith [hnn]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                linarith [h1d]
              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))
              have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb19 : 2 ≤ D'.factorization 19 := by omega
              by_cases hsp : D'.factorization 23 ≤ 1
              · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
                  linarith [hnn]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
                  have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                  linarith [h1d]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                  linarith [hnn]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                  linarith [h1d]
                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))
                have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                linarith [hb1, hmul, hcert]
              · have hlb23 : 2 ≤ D'.factorization 23 := by omega
                by_cases hsp : D'.factorization 3 ≤ 5
                · by_cases hsp : D'.factorization 19 ≤ 2
                  · by_cases hsp : D'.factorization 23 ≤ 2
                    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) := by
                        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
                        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) := by
                        have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) := by
                        have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                        linarith [h1d]
                      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) by norm_num))
                      have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                      linarith [hb1, hmul, hcert]
                    · have hlb23 : 3 ≤ D'.factorization 23 := by omega
                      have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                        have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                        have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                        linarith [h1d]
                      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)))) (h1u3)
                      have hDge : ((18144537597 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                        rw [hDprod]
                        have heq : ((18144537597 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (5) * ((((17 : ℕ) : ℚ)) ^ (1) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (3)))) := by norm_num
                        rw [heq]
                        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                      have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((18144537597 : ℕ) : ℚ) :=
                        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                      have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((18144537597 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                      have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                      linarith [hb2, hmulge, hcert, hKDle]
                  · have hlb19 : 3 ≤ D'.factorization 19 := by omega
                    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                      have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                      have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                      linarith [h1d]
                    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u3)
                    have hDge : ((14988965841 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                      rw [hDprod]
                      have heq : ((14988965841 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (5) * ((((17 : ℕ) : ℚ)) ^ (1) * ((((19 : ℕ) : ℚ)) ^ (3) * (((23 : ℕ) : ℚ)) ^ (2)))) := by norm_num
                      rw [heq]
                      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                    have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((14988965841 : ℕ) : ℚ) :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                    have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((14988965841 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                    have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                    linarith [hb2, hmulge, hcert, hKDle]
                · have hlb3 : 6 ≤ D'.factorization 3 := by omega
                  have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                    have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                    have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                    have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u3)
                  have hDge : ((2366678817 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                    rw [hDprod]
                    have heq : ((2366678817 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (6) * ((((17 : ℕ) : ℚ)) ^ (1) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (2)))) := by norm_num
                    rw [heq]
                    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                  have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((2366678817 : ℕ) : ℚ) :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                  have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((2366678817 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                  linarith [hb2, hmulge, hcert, hKDle]
          · have hlb17 : 2 ≤ D'.factorization 17 := by omega
            by_cases hsp : D'.factorization 19 ≤ 1
            · by_cases hsp : D'.factorization 23 ≤ 1
              · by_cases hsp : D'.factorization 3 ≤ 5
                · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) := by
                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                    linarith [hnn]
                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                    have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                    linarith [h1d]
                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                    have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) by norm_num))
                  have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                  linarith [hb1, hmul, hcert]
                · have hlb3 : 6 ≤ D'.factorization 3 := by omega
                  by_cases hsp : D'.factorization 3 ≤ 6
                  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                      linarith [hnn]
                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                      have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                      have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                      linarith [h1d]
                    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                    have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                    linarith [hb1, hmul, hcert]
                  · have hlb3 : 7 ≤ D'.factorization 3 := by omega
                    by_cases hsp : D'.factorization 17 ≤ 2
                    · by_cases hsp : D'.factorization 3 ≤ 7
                      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) := by
                          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                          have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                          have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                          linarith [h1d]
                        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) by norm_num))
                        have hcert : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) < (2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) + 1)) := by
                          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                        linarith [hb1, hmul, hcert]
                      · have hlb3 : 8 ≤ D'.factorization 3 := by omega
                        have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (8 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (8 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                          have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                          have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                          linarith [h1d]
                        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (8 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
                        have hDge : ((828608373 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                          rw [hDprod]
                          have heq : ((828608373 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (8) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (1) * (((23 : ℕ) : ℚ)) ^ (1)))) := by norm_num
                          rw [heq]
                          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                        have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((828608373 : ℕ) : ℚ) :=
                          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                        have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((828608373 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (8 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                        have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (8 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                        linarith [hb2, hmulge, hcert, hKDle]
                    · have hlb17 : 3 ≤ D'.factorization 17 := by omega
                      have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                        have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                        have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                        linarith [h1d]
                      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
                      have hDge : ((4695447447 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                        rw [hDprod]
                        have heq : ((4695447447 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (7) * ((((17 : ℕ) : ℚ)) ^ (3) * ((((19 : ℕ) : ℚ)) ^ (1) * (((23 : ℕ) : ℚ)) ^ (1)))) := by norm_num
                        rw [heq]
                        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                      have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((4695447447 : ℕ) : ℚ) :=
                        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                      have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((4695447447 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                      have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                      linarith [hb2, hmulge, hcert, hKDle]
              · have hlb23 : 2 ≤ D'.factorization 23 := by omega
                have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                  linarith [h1d]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                  have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                  linarith [h1d]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                  linarith [h1d]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                  linarith [h1d]
                have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u3)
                have hDge : ((705851577 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                  rw [hDprod]
                  have heq : ((705851577 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (5) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (1) * (((23 : ℕ) : ℚ)) ^ (2)))) := by norm_num
                  rw [heq]
                  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
                have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((705851577 : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((705851577 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                linarith [hb2, hmulge, hcert, hKDle]
            · have hlb19 : 2 ≤ D'.factorization 19 := by omega
              have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                linarith [h1d]
              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                linarith [h1d]
              have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) := mul_le_mul hf3 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u3)
              have hDge : ((583094781 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                rw [hDprod]
                have heq : ((583094781 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (5) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (1)))) := by norm_num
                rw [heq]
                exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)
              have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((583094781 : ℕ) : ℚ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
              have hcert : 2 * ((7 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((583094781 : ℕ) : ℚ) < (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmulge : (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1))))) * (((7 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1))))) * (((7 : ℕ) : ℚ) + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
              linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_B_3_11_17_19_23_q13 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,11,17,19,23} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((13 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((13 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((13 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((13 : ℕ) : ℚ) * (D' : ℚ) ≤ (((50 : ℕ) : ℚ)))
    (hbig : 100000000 < 13 * D') : False := by
  have hSprime : ∀ p ∈ ({3,11,17,19,23} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hlb19 : 1 ≤ D'.factorization 19 :=
    (by norm_num : Nat.Prime 19).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (19 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu119 : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u19 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by linarith [hu119]
  have hlb23 : 1 ≤ D'.factorization 23 :=
    (by norm_num : Nat.Prime 23).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (23 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu123 : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u23 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by linarith [hu123]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((17 : ℕ) : ℚ)) ^ (D'.factorization 17) * ((((19 : ℕ) : ℚ)) ^ (D'.factorization 19) * (((23 : ℕ) : ℚ)) ^ (D'.factorization 23))))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
      linarith [hnn]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
      linarith [hnn]
    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
      linarith [hnn]
    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
      linarith [hnn]
    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
    have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * (1 * 1)))) < (2 * ((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) + 1)) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
    linarith [hb1, hmul, hcert]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    by_cases hsp : D'.factorization 3 ≤ 2
    · by_cases hsp : D'.factorization 11 ≤ 1
      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
          linarith [h1d]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
          linarith [hnn]
        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb11 : 2 ≤ D'.factorization 11 := by omega
        by_cases hsp : D'.factorization 17 ≤ 1
        · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
            have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
            linarith [h1d]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
            linarith [hnn]
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
            have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
            linarith [h1d]
          have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
            linarith [hnn]
          have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
            linarith [hnn]
          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
          have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) < (2 * ((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) + 1)) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
          linarith [hb1, hmul, hcert]
        · have hlb17 : 2 ≤ D'.factorization 17 := by omega
          by_cases hsp : D'.factorization 19 ≤ 1
          · by_cases hsp : D'.factorization 23 ≤ 1
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                linarith [h1d]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                linarith [hnn]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                linarith [hnn]
              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                linarith [h1d]
              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                linarith [h1d]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
              have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb23 : 2 ≤ D'.factorization 23 := by omega
              by_cases hsp : D'.factorization 11 ≤ 2
              · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                  linarith [h1d]
                have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) := by
                  have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                  linarith [h1d]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                  linarith [hnn]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                  linarith [h1d]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                  linarith [hnn]
                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
                have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) + 1)) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                linarith [hb1, hmul, hcert]
              · have hlb11 : 3 ≤ D'.factorization 11 := by omega
                have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                  linarith [h1d]
                have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                  have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                  linarith [h1d]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                  have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                  linarith [h1d]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                  linarith [h1d]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                  linarith [h1d]
                have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
                have hDge : ((34795868481 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                  rw [hDprod]
                  have heq : ((34795868481 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (3) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (1) * (((23 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                  rw [heq]
                  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((34795868481 : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                have hcert : 2 * ((13 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((34795868481 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((13 : ℕ) : ℚ) + 1) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((13 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((13 : ℕ) : ℚ) + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                linarith [hb2, hmulge, hcert, hKDle]
          · have hlb19 : 2 ≤ D'.factorization 19 := by omega
            have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
              linarith [h1d]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
              linarith [h1d]
            have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
              have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
              linarith [h1d]
            have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
              have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
              linarith [h1d]
            have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
            have hDge : ((2613128463 : ℕ) : ℚ) ≤ (D' : ℚ) := by
              rw [hDprod]
              have heq : ((2613128463 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (2) * ((((11 : ℕ) : ℚ)) ^ (2) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (1))))) := by norm_num
              rw [heq]
              exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
            have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((2613128463 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
            have hcert : 2 * ((13 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((2613128463 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((13 : ℕ) : ℚ) + 1) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((13 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((13 : ℕ) : ℚ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
            linarith [hb2, hmulge, hcert, hKDle]
    · have hlb3 : 3 ≤ D'.factorization 3 := by omega
      have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
        have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
        linarith [h1d]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
        have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
        linarith [h1d]
      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
        have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
        linarith [h1d]
      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
        have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
        linarith [h1d]
      have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))))) (h1u3)
      have hDge : ((2206413 : ℕ) : ℚ) ≤ (D' : ℚ) := by
        rw [hDprod]
        have heq : ((2206413 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (3) * ((((11 : ℕ) : ℚ)) ^ (1) * ((((17 : ℕ) : ℚ)) ^ (1) * ((((19 : ℕ) : ℚ)) ^ (1) * (((23 : ℕ) : ℚ)) ^ (1))))) := by norm_num
        rw [heq]
        exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
      have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((2206413 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
      have hcert : 2 * ((13 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((2206413 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((13 : ℕ) : ℚ) + 1) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) * (((13 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((13 : ℕ) : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
      linarith [hb2, hmulge, hcert, hKDle]

theorem w20grid_B_3_11_17_19_23_q29 {D' : ℕ} (hD'0 : D' ≠ 0)
    (hsupp : D'.primeFactors = ({3,11,17,19,23} : Finset ℕ))
    (hE0 : (0 : ℚ) ≤ (((29 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((29 : ℕ) : ℚ) * (D' : ℚ))
    (hEK : (((29 : ℕ) : ℚ) + 1) * (sigma D' : ℚ) - 2 * ((29 : ℕ) : ℚ) * (D' : ℚ) ≤ (((50 : ℕ) : ℚ)))
    (hbig : 100000000 < 29 * D') : False := by
  have hSprime : ∀ p ∈ ({3,11,17,19,23} : Finset ℕ), p.Prime := by
    intro p hp
    fin_cases hp <;> norm_num
  have hlb3 : 1 ≤ D'.factorization 3 :=
    (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (3 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu13 : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u3 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by linarith [hu13]
  have hlb11 : 1 ≤ D'.factorization 11 :=
    (by norm_num : Nat.Prime 11).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (11 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu111 : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u11 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by linarith [hu111]
  have hlb17 : 1 ≤ D'.factorization 17 :=
    (by norm_num : Nat.Prime 17).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (17 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu117 : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u17 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by linarith [hu117]
  have hlb19 : 1 ≤ D'.factorization 19 :=
    (by norm_num : Nat.Prime 19).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (19 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu119 : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u19 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by linarith [hu119]
  have hlb23 : 1 ≤ D'.factorization 23 :=
    (by norm_num : Nat.Prime 23).factorization_pos_of_dvd hD'0
      (Nat.mem_primeFactors.mp (show (23 : ℕ) ∈ D'.primeFactors by rw [hsupp]; decide)).2.1
  have hu123 : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _)]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have h1u23 : (0 : ℚ) ≤ 1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by linarith [hu123]
  have hSinfpos : (0 : ℚ) < ∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    fin_cases hp <;> norm_num
  have hD'pos : (0 : ℚ) < (D' : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hD'0
  obtain ⟨hb1, hb2⟩ := w20g_prod_bounds hSprime hD'0 hsupp hE0 hEK
  have hexp : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ (D'.factorization p + 1))) = ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := by
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  rw [hexp] at hb1 hb2
  have hDprod : (D' : ℚ) = ((((3 : ℕ) : ℚ)) ^ (D'.factorization 3) * ((((11 : ℕ) : ℚ)) ^ (D'.factorization 11) * ((((17 : ℕ) : ℚ)) ^ (D'.factorization 17) * ((((19 : ℕ) : ℚ)) ^ (D'.factorization 19) * (((23 : ℕ) : ℚ)) ^ (D'.factorization 23))))) := by
    rw [w18_Mprod_of_supp hD'0 hsupp]
    simp only [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
  by_cases hsp : D'.factorization 3 ≤ 1
  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) := by
      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
      linarith [h1d]
    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
      linarith [hnn]
    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
      linarith [hnn]
    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
      linarith [hnn]
    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
      linarith [hnn]
    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))
    have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
    linarith [hb1, hmul, hcert]
  · have hlb3 : 2 ≤ D'.factorization 3 := by omega
    by_cases hsp : D'.factorization 3 ≤ 2
    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) := by
        have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
        linarith [h1d]
      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
        linarith [hnn]
      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
        linarith [hnn]
      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
        linarith [hnn]
      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
        linarith [hnn]
      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))
      have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
      linarith [hb1, hmul, hcert]
    · have hlb3 : 3 ≤ D'.factorization 3 := by omega
      by_cases hsp : D'.factorization 3 ≤ 3
      · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) := by
          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
          linarith [h1d]
        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
          linarith [hnn]
        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
          linarith [hnn]
        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
          linarith [hnn]
        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
          have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
          linarith [hnn]
        have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))
        have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
        have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
        linarith [hb1, hmul, hcert]
      · have hlb3 : 4 ≤ D'.factorization 3 := by omega
        by_cases hsp : D'.factorization 11 ≤ 1
        · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
            linarith [hnn]
          have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) := by
            have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
              one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
            linarith [h1d]
          have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
            linarith [hnn]
          have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
            linarith [hnn]
          have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
            have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
            linarith [hnn]
          have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ 1 by norm_num))
          have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
            norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
          have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
          linarith [hb1, hmul, hcert]
        · have hlb11 : 2 ≤ D'.factorization 11 := by omega
          by_cases hsp : D'.factorization 3 ≤ 4
          · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) := by
              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
              linarith [h1d]
            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
              linarith [hnn]
            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
              linarith [hnn]
            have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
              linarith [hnn]
            have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
              linarith [hnn]
            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * (1 * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))
            have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (4 + 1)) * (1 * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
            have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
            linarith [hb1, hmul, hcert]
          · have hlb3 : 5 ≤ D'.factorization 3 := by omega
            by_cases hsp : D'.factorization 17 ≤ 1
            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
                linarith [hnn]
              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                linarith [hnn]
              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) := by
                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                linarith [h1d]
              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                linarith [hnn]
              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                linarith [hnn]
              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ (1 * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ 1 by norm_num))
              have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (1 + 1)) * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
              linarith [hb1, hmul, hcert]
            · have hlb17 : 2 ≤ D'.factorization 17 := by omega
              by_cases hsp : D'.factorization 19 ≤ 1
              · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
                  linarith [hnn]
                have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                  linarith [hnn]
                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                  linarith [hnn]
                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) := by
                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                  linarith [h1d]
                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                  linarith [hnn]
                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ (1 * (1 * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ 1 by norm_num))
                have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * (1 * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (1 + 1)) * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                linarith [hb1, hmul, hcert]
              · have hlb19 : 2 ≤ D'.factorization 19 := by omega
                by_cases hsp : D'.factorization 23 ≤ 1
                · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
                    linarith [hnn]
                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                    linarith [hnn]
                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                    linarith [hnn]
                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                    linarith [hnn]
                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)) := by
                    have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                    linarith [h1d]
                  have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ (1 * (1 * (1 * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ 1 by norm_num))
                  have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * (1 * (1 * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (1 + 1)))))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                  have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                  linarith [hb1, hmul, hcert]
                · have hlb23 : 2 ≤ D'.factorization 23 := by omega
                  by_cases hsp : D'.factorization 3 ≤ 5
                  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) := by
                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                      linarith [h1d]
                    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                      linarith [hnn]
                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                      linarith [hnn]
                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                      linarith [hnn]
                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                      linarith [hnn]
                    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * (1 * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) by norm_num))
                    have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (5 + 1)) * (1 * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                    linarith [hb1, hmul, hcert]
                  · have hlb3 : 6 ≤ D'.factorization 3 := by omega
                    by_cases hsp : D'.factorization 11 ≤ 2
                    · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ 1 := by
                        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) := by positivity
                        linarith [hnn]
                      have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) := by
                        have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                          one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                        linarith [h1d]
                      have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                        linarith [hnn]
                      have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                        linarith [hnn]
                      have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                        have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                        linarith [hnn]
                      have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ 1 by norm_num))
                      have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * (1 * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                        norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                      have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                      linarith [hb1, hmul, hcert]
                    · have hlb11 : 3 ≤ D'.factorization 11 := by omega
                      by_cases hsp : D'.factorization 3 ≤ 6
                      · by_cases hsp : D'.factorization 17 ≤ 2
                        · by_cases hsp : D'.factorization 19 ≤ 2
                          · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                              linarith [hnn]
                            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) := by
                              have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                              have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                              linarith [hnn]
                            have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                            have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                            have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                            linarith [hb1, hmul, hcert]
                          · have hlb19 : 3 ≤ D'.factorization 19 := by omega
                            by_cases hsp : D'.factorization 23 ≤ 2
                            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                linarith [h1d]
                              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                                linarith [hnn]
                              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                linarith [h1d]
                              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                                linarith [hnn]
                              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                linarith [h1d]
                              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                              have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                              linarith [hb1, hmul, hcert]
                            · have hlb23 : 3 ≤ D'.factorization 23 := by omega
                              by_cases hsp : D'.factorization 11 ≤ 3
                              · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) := by
                                  have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                  have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ 1 := by
                                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) := by positivity
                                  linarith [hnn]
                                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                                  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                                  linarith [hnn]
                                have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                                have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * (1 * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                                linarith [hb1, hmul, hcert]
                              · have hlb11 : 4 ≤ D'.factorization 11 := by omega
                                by_cases hsp : D'.factorization 19 ≤ 3
                                · by_cases hsp : D'.factorization 11 ≤ 4
                                  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) := by
                                      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) := by
                                      have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                                      linarith [hnn]
                                    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                                    have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                                    linarith [hb1, hmul, hcert]
                                  · have hlb11 : 5 ≤ D'.factorization 11 := by omega
                                    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (5 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                                      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (5 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                                      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                                      have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                                      have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (5 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))))) (h1u3)
                                    have hDge : ((2831607850873879143 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                                      rw [hDprod]
                                      have heq : ((2831607850873879143 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (6) * ((((11 : ℕ) : ℚ)) ^ (5) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (3) * (((23 : ℕ) : ℚ)) ^ (3))))) := by norm_num
                                      rw [heq]
                                      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                                    have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((2831607850873879143 : ℕ) : ℚ) :=
                                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                                    have hcert : 2 * ((29 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((2831607850873879143 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                    have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (5 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                                    linarith [hb2, hmulge, hcert, hKDle]
                                · have hlb19 : 4 ≤ D'.factorization 19 := by omega
                                  have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                                    have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                                    have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                                    have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                                    have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))))) (h1u3)
                                  have hDge : ((4890959015145791247 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                                    rw [hDprod]
                                    have heq : ((4890959015145791247 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (6) * ((((11 : ℕ) : ℚ)) ^ (4) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (4) * (((23 : ℕ) : ℚ)) ^ (3))))) := by norm_num
                                    rw [heq]
                                    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                                  have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((4890959015145791247 : ℕ) : ℚ) :=
                                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                                  have hcert : 2 * ((29 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((4890959015145791247 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                  have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (4 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                                  linarith [hb2, hmulge, hcert, hKDle]
                        · have hlb17 : 3 ≤ D'.factorization 17 := by omega
                          by_cases hsp : D'.factorization 19 ≤ 2
                          · by_cases hsp : D'.factorization 23 ≤ 2
                            · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                                have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                linarith [h1d]
                              have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ 1 := by
                                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) := by positivity
                                linarith [hnn]
                              have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                                have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                                linarith [hnn]
                              have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                linarith [h1d]
                              have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                                  one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                linarith [h1d]
                              have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                              have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * (1 * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                                norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                              have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                              linarith [hb1, hmul, hcert]
                            · have hlb23 : 3 ≤ D'.factorization 23 := by omega
                              by_cases hsp : D'.factorization 11 ≤ 3
                              · by_cases hsp : D'.factorization 17 ≤ 3
                                · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                                    have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) := by
                                    have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) := by
                                    have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                    have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                                      one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                    linarith [h1d]
                                  have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ 1 := by
                                    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) := by positivity
                                    linarith [hnn]
                                  have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                                  have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * 1)))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                                    norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                  have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                                  linarith [hb1, hmul, hcert]
                                · have hlb17 : 4 ≤ D'.factorization 17 := by omega
                                  by_cases hsp : D'.factorization 23 ≤ 3
                                  · have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) := by
                                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) := by
                                      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) ≤ 1 := by
                                      have hnn : (0 : ℚ) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) := by positivity
                                      linarith [hnn]
                                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) := by
                                      have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) := by
                                      have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hprodle : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) (h1u23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (mul_nonneg h1u19 (h1u23)) ((show (0 : ℚ) ≤ 1 by norm_num))) (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (mul_nonneg h1u11 (mul_nonneg h1u17 (mul_nonneg h1u19 (h1u23)))) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) by norm_num))
                                    have hcert : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * (1 * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) < (2 * ((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) + 1)) := by
                                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                    have hmul := mul_le_mul_of_nonneg_left hprodle hSinfpos.le
                                    linarith [hb1, hmul, hcert]
                                  · have hlb23 : 4 ≤ D'.factorization 23 := by omega
                                    have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                                      have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                                      have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                                      have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                                      have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                                      have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1) :=
                                        one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                      linarith [h1d]
                                    have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num))))) (h1u3)
                                    have hDge : ((8186906213466148179 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                                      rw [hDprod]
                                      have heq : ((8186906213466148179 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (6) * ((((11 : ℕ) : ℚ)) ^ (3) * ((((17 : ℕ) : ℚ)) ^ (4) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (4))))) := by norm_num
                                      rw [heq]
                                      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                                    have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((8186906213466148179 : ℕ) : ℚ) :=
                                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                                    have hcert : 2 * ((29 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((8186906213466148179 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                                      norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                    have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (4 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                                    linarith [hb2, hmulge, hcert, hKDle]
                              · have hlb11 : 4 ≤ D'.factorization 11 := by omega
                                have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                                  have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                                  have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                                  have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                                  have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                                  have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1) :=
                                    one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                                  linarith [h1d]
                                have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num))))) (h1u3)
                                have hDge : ((230322169688305959 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                                  rw [hDprod]
                                  have heq : ((230322169688305959 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (6) * ((((11 : ℕ) : ℚ)) ^ (4) * ((((17 : ℕ) : ℚ)) ^ (3) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (3))))) := by norm_num
                                  rw [heq]
                                  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                                have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((230322169688305959 : ℕ) : ℚ) :=
                                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                                have hcert : 2 * ((29 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((230322169688305959 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                                  norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                                have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (4 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (3 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                                linarith [hb2, hmulge, hcert, hKDle]
                          · have hlb19 : 3 ≤ D'.factorization 19 := by omega
                            have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                              have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                              have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                              have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                              have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                              linarith [h1d]
                            have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                              have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                                one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                              linarith [h1d]
                            have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
                            have hDge : ((17296921834299657 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                              rw [hDprod]
                              have heq : ((17296921834299657 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (6) * ((((11 : ℕ) : ℚ)) ^ (3) * ((((17 : ℕ) : ℚ)) ^ (3) * ((((19 : ℕ) : ℚ)) ^ (3) * (((23 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                              rw [heq]
                              exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                            have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((17296921834299657 : ℕ) : ℚ) :=
                              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                            have hcert : 2 * ((29 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((17296921834299657 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                              norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                            have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (6 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (3 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                            linarith [hb2, hmulge, hcert, hKDle]
                      · have hlb3 : 7 ≤ D'.factorization 3 := by omega
                        have hf3 : (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) ≤ (1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) := by
                          have h1d : (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1) ≤ (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 3 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf11 : (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) := by
                          have h1d : (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1) ≤ (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 11 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf17 : (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) := by
                          have h1d : (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1) ≤ (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 17 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf19 : (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) := by
                          have h1d : (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1) ≤ (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 19 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega))
                          linarith [h1d]
                        have hf23 : (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)) := by
                          have h1d : (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1) ≤ (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1) :=
                            one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (show (0 : ℕ) < 23 by norm_num)) _) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega))
                          linarith [h1d]
                        have hprodge : ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) ≤ ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) := mul_le_mul hf3 (mul_le_mul hf11 (mul_le_mul hf17 (mul_le_mul hf19 (hf23) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)) (h1u19)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))) (h1u17)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num)))) (h1u11)) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) (mul_nonneg (show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num) ((show (0 : ℚ) ≤ (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)) by norm_num))))) (h1u3)
                        have hDge : ((160652524776777 : ℕ) : ℚ) ≤ (D' : ℚ) := by
                          rw [hDprod]
                          have heq : ((160652524776777 : ℕ) : ℚ) = ((((3 : ℕ) : ℚ)) ^ (7) * ((((11 : ℕ) : ℚ)) ^ (3) * ((((17 : ℕ) : ℚ)) ^ (2) * ((((19 : ℕ) : ℚ)) ^ (2) * (((23 : ℕ) : ℚ)) ^ (2))))) := by norm_num
                          rw [heq]
                          exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 3 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 11 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 17 by norm_num)) (by omega)) (mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 19 by norm_num)) (by omega)) (pow_le_pow_right₀ (by exact_mod_cast (show (1 : ℕ) ≤ 23 by norm_num)) (by omega)) ((by positivity)) (by positivity)) (mul_nonneg (by positivity) ((by positivity))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity)))) (by positivity)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) ((by positivity))))) (by positivity)
                        have hKDle : (((50 : ℕ) : ℚ)) / (D' : ℚ) ≤ (((50 : ℕ) : ℚ)) / ((160652524776777 : ℕ) : ℚ) :=
                          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDge
                        have hcert : 2 * ((29 : ℕ) : ℚ) + (((50 : ℕ) : ℚ)) / ((160652524776777 : ℕ) : ℚ) < (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((29 : ℕ) : ℚ) + 1) := by
                          norm_num [Finset.prod_insert (show (3 : ℕ) ∉ ({11,17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (11 : ℕ) ∉ ({17,19,23} : Finset ℕ) by decide), Finset.prod_insert (show (17 : ℕ) ∉ ({19,23} : Finset ℕ) by decide), Finset.prod_insert (show (19 : ℕ) ∉ ({23} : Finset ℕ) by decide), Finset.prod_singleton]
                        have hmulge : (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (7 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (3 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (2 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (2 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (2 + 1)))))) * (((29 : ℕ) : ℚ) + 1) ≤ (∏ p ∈ ({3,11,17,19,23} : Finset ℕ), (p : ℚ) / ((p : ℚ) - 1)) * ((1 - (1 : ℚ) / (((3 : ℕ) : ℚ)) ^ (D'.factorization 3 + 1)) * ((1 - (1 : ℚ) / (((11 : ℕ) : ℚ)) ^ (D'.factorization 11 + 1)) * ((1 - (1 : ℚ) / (((17 : ℕ) : ℚ)) ^ (D'.factorization 17 + 1)) * ((1 - (1 : ℚ) / (((19 : ℕ) : ℚ)) ^ (D'.factorization 19 + 1)) * (1 - (1 : ℚ) / (((23 : ℕ) : ℚ)) ^ (D'.factorization 23 + 1)))))) * (((29 : ℕ) : ℚ) + 1) :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodge hSinfpos.le) (by positivity)
                        linarith [hb2, hmulge, hcert, hKDle]

end Erdos470
