import Erdos470.Fringe
import Mathlib.Tactic

/-!
# Regime I base case, `ω(M) = 1` (pure prime powers)

**Theorem A.** A pure prime power `M = p^a`, `p ≥ 3` prime, is never deficient-and-admissible:
admissibility `I(M) > 2 − 2/(q+1)` (with `q ≥ p+2` prime) forces `I(M) > 3/2`, while
`I(M) ≤ p/(p−1) ≤ 3/2`.  This removes the `ω(M) = 1` branch of the Regime-I base-case
enumeration.  Every statement is proved; no computation is used as a premise.
-/
namespace Erdos470

/-- `(∑_{i≤a} p^i)·(p−1) = p^(a+1) − 1` over `ℚ` (geometric telescoping). -/
lemma sigma_prime_pow_mul (p a : ℕ) :
    ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i)) * ((p : ℚ) - 1) = (p : ℚ) ^ (a + 1) - 1 :=
  geom_sum_mul (p : ℚ) (a + 1)

/-- For an odd prime `p ≥ 3`, `σ(p^a)/p^a ≤ p/(p−1)`. -/
lemma sigma_prime_pow_div_le (p a : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ (p : ℚ) / (p - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpne : (p : ℚ) ≠ 0 := by positivity
  have hp1pos : 0 < (p : ℚ) - 1 := by linarith
  have hpa : (0 : ℚ) < (p : ℚ) ^ a := by positivity
  have key : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) := by
    rw [sigma_prime_pow_sum hp]
    push_cast
    rw [div_mul_eq_mul_div, sigma_prime_pow_mul p a]
    rw [div_le_iff₀ hpa]
    have hpow : (p : ℚ) * (p : ℚ) ^ a = (p : ℚ) ^ (a + 1) := by rw [pow_succ']
    rw [hpow]
    linarith [pow_pos (by linarith : (0 : ℚ) < p) (a + 1)]
  exact (le_div_iff₀ hp1pos).mpr key

/-- `p/(p−1) ≤ 3/2` for `p ≥ 3`. -/
lemma p_div_p_sub_one_le (p : ℕ) (hp3 : 3 ≤ p) : (p : ℚ) / (p - 1) ≤ 3 / 2 := by
  have h3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have h0 : 0 < (p : ℚ) - 1 := by linarith
  rw [div_le_iff₀ h0]
  nlinarith

/-- **Theorem A (`ω(M) = 1`).**  A pure prime power `M = p^a`, `p ≥ 3`, is not
deficient-and-admissible. -/
theorem pure_power_not_admissible (p a : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (q : ℕ) (hq : q ≥ p + 2)
    (hadm : 2 - (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) < 2 / (q + 1)) :
    False := by
  have hq3 : (3 : ℕ) ≤ q := by omega
  have hq1pos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hq4 : (4 : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast (by omega : 4 ≤ q + 1)
  have hdiv : 2 / ((q : ℚ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hq1pos]; linarith
  have hlow : (3 : ℚ) / 2 ≤ 2 - 2 / ((q : ℚ) + 1) := by linarith
  have hI_gt : (2 : ℚ) - 2 / ((q : ℚ) + 1) < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := by
    have : 2 / (q + 1) = 2 / ((q : ℚ) + 1) := by norm_num
    linarith [hadm]
  have hI_gt32 : (3 : ℚ) / 2 < (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := lt_of_le_of_lt hlow hI_gt
  have hI_le : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 3 / 2 :=
    le_trans (sigma_prime_pow_div_le p a hp hp3) (p_div_p_sub_one_le p hp3)
  linarith


/-- `q/(q−1) ≤ 7/6` for `q ≥ 7`. -/
lemma q_div_q_sub_one_le (q : ℕ) (hq : 7 ≤ q) : (q : ℚ) / (q - 1) ≤ 7 / 6 := by
  have h7 : (7 : ℚ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < (q : ℚ) - 1 := by linarith
  rw [div_le_iff₀ h0]
  nlinarith

/-- **Theorem B (`ω(M) = 2`).**  If `M = p^a q^b` (`3 ≤ p < q` primes) is admissible with a
    prime `q' > q`, then `(p,q) = (3,5)`.  So every `ω = 2` shape other than `3^a·5^b` is
    excluded.  Proof: `I(M) ≤ (p/(p−1))(q/(q−1)) ≤ (3/2)(7/6) = 7/4`, while admissibility
    gives `I(M) > 2 − 2/(q'+1) ≥ 2 − 2/10 = 9/5 > 7/4`. -/
theorem two_prime_shape (p q a b : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hp3 : 3 ≤ p) (hq7 : 7 ≤ q)
    (q' : ℕ) (hq' : Nat.Prime q') (hq'gt : q < q')
    (hadm : 2 - (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ) < 2 / (q' + 1)) :
    False := by
  -- coprimality of p^a and q^b
  have hpq_cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with h | h
    · exact hp.ne_one h
    · omega)
  have hcop : (p ^ a).Coprime (q ^ b) := Nat.Coprime.pow a b hpq_cop
  -- I(M) ≤ (3/2)(7/6) = 7/4
  have hpbound : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ 3 / 2 :=
    le_trans (sigma_prime_pow_div_le p a hp hp3) (p_div_p_sub_one_le p hp3)
  have hqbound : (sigma (q ^ b) : ℚ) / (q ^ b : ℚ) ≤ 7 / 6 :=
    le_trans (sigma_prime_pow_div_le q b hq (by omega)) (q_div_q_sub_one_le q hq7)
  have hI_le : (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ) ≤ 7 / 4 := by
    have heq : (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ)
        = ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ)) := by
      rw [sigma_mul_of_coprime hcop]
      push_cast
      have hp0 : (p : ℚ) ^ a ≠ 0 := by positivity
      have hq0 : (q : ℚ) ^ b ≠ 0 := by positivity
      field_simp
    rw [heq]
    calc ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
        ≤ (3 / 2) * (7 / 6) := mul_le_mul hpbound hqbound (by positivity) (by norm_num)
      _ = 7 / 4 := by norm_num
  -- q' ≥ 9, hence 2 − 2/(q'+1) ≥ 9/5
  have hq'odd : Odd q' := hq'.odd_iff.mpr (by omega)
  have hq'8 : 8 ≤ q' := by omega
  have hq'9 : 9 ≤ q' := by
    obtain ⟨k, hk⟩ := hq'odd
    omega
  have hq'1pos : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (9 : ℚ) / 5 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 5 := by
      rw [div_le_iff₀ hq'1pos]
      have : (10 : ℚ) ≤ (q' : ℚ) + 1 := by exact_mod_cast (by omega : 10 ≤ q' + 1)
      linarith
    linarith
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hI_gt : 2 - 2 / ((q' : ℚ) + 1) < (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ) := by
    linarith [hadm, hcast]
  have : (9 : ℚ) / 5 < (sigma (p ^ a * q ^ b) : ℚ) / (p ^ a * q ^ b : ℚ) :=
    lt_of_le_of_lt hlow hI_gt
  linarith [hI_le, this]

/-- `I(3^a·5^b) ≤ (3/2)(5/4) = 15/8`. -/
lemma three_five_I_le (a b : ℕ) :
    (sigma (3 ^ a * 5 ^ b) : ℚ) / (3 ^ a * 5 ^ b : ℚ) ≤ 15 / 8 := by
  have hcop : (3 ^ a).Coprime (5 ^ b) := Nat.Coprime.pow a b (by norm_num)
  have h3 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ 3 / 2 :=
    le_trans (sigma_prime_pow_div_le 3 a (by norm_num) (by norm_num)) (by norm_num)
  have h5 : (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) ≤ 5 / 4 :=
    le_trans (sigma_prime_pow_div_le 5 b (by norm_num) (by norm_num)) (by norm_num)
  have heq : (sigma (3 ^ a * 5 ^ b) : ℚ) / (3 ^ a * 5 ^ b : ℚ)
      = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ)) := by
    rw [sigma_mul_of_coprime hcop]
    push_cast
    have h30 : (3 : ℚ) ^ a ≠ 0 := by positivity
    have h50 : (5 : ℚ) ^ b ≠ 0 := by positivity
    field_simp
  rw [heq]
  calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
      ≤ (3 / 2) * (5 / 4) := mul_le_mul h3 h5 (by positivity) (by norm_num)
    _ = 15 / 8 := by norm_num

/-- **Admissible `M = 3^a·5^b` forces `q ≤ 13`.**  From `2q/(q+1) < I(M) ≤ 15/8` we get
    `16q < 15(q+1)`, i.e. `q < 15`; `q` prime `> 5` then gives `q ≤ 13`. -/
theorem three_five_q_le (a b q : ℕ) (hq : Nat.Prime q) (hq5 : 5 < q)
    (hadm : 2 * (q : ℚ) / (q + 1) < (sigma (3 ^ a * 5 ^ b) : ℚ) / (3 ^ a * 5 ^ b : ℚ)) :
    q ≤ 13 := by
  have hq1pos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) * (q : ℚ) / (q + 1) = 2 * (q : ℚ) / ((q : ℚ) + 1) := by norm_num
  have hlt : 2 * (q : ℚ) / ((q : ℚ) + 1) < 15 / 8 := by
    rw [← hcast]
    exact lt_of_lt_of_le hadm (three_five_I_le a b)
  have hcross : 2 * (q : ℚ) < (15 / 8) * ((q : ℚ) + 1) :=
    (div_lt_iff₀ hq1pos).mp hlt
  have hq15 : (q : ℚ) < 15 := by nlinarith
  have hq15n : q < 15 := by exact_mod_cast hq15
  have hqne : q ≠ 14 := by rintro rfl; norm_num at hq
  omega

/-- **Small-divisor grace.**  For every `M ≠ 0` and every `D ≤ 12` with `D ≥ 1`,
    `Ψ'_M(D) ≥ 2D − 24`: indeed `Ψ'_M(D) ≥ 1` (as `1 | M`, `1 ≤ D`) while `2D − 24 ≤ 0`. -/
theorem star_small {M : ℕ} (hM : M ≠ 0) (D : ℕ) (hD1 : 1 ≤ D) (hD12 : D ≤ 12) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  have hmem : 1 ∈ M.divisors := by rw [Nat.mem_divisors]; exact ⟨one_dvd M, hM⟩
  have hle : (if (1 : ℕ) < D + 1 then (1 : ℕ) else 0) ≤ Psi M (D + 1) := by
    unfold Psi
    exact Finset.single_le_sum (f := fun d => if d < D + 1 then d else 0)
      (fun i _ => Nat.zero_le _) hmem
  have hone : (if (1 : ℕ) < D + 1 then (1 : ℕ) else 0) = 1 := if_pos (by omega)
  have hPsi : 1 ≤ Psi M (D + 1) := by rw [hone] at hle; exact hle
  have : (2 * D : ℤ) - 24 ≤ 1 := by omega
  linarith [this, show (1 : ℤ) ≤ (Psi M (D + 1) : ℤ) by exact_mod_cast hPsi]


/-- **(★) for the surviving `ω=2` shape.**  If `M = 3^a·5^b` is admissible (prime `q > 5`,
    `2q/(q+1) < I(M)`), then every divisor `D` of `M` with `D < q` satisfies the 24-grace
    target `Ψ'_M(D) ≥ 2D − 24`.  (Admissibility gives `q ≤ 13`, so `D ≤ 12`, and
    `star_small` applies.) -/
theorem three_five_star (a b q D : ℕ) (hq : Nat.Prime q) (hq5 : 5 < q)
    (hadm : 2 * (q : ℚ) / (q + 1) < (sigma (3 ^ a * 5 ^ b) : ℚ) / (3 ^ a * 5 ^ b : ℚ))
    (hD1 : 1 ≤ D) (hDq : D < q) :
    (2 * D : ℤ) - 24 ≤ (Psi (3 ^ a * 5 ^ b) (D + 1) : ℤ) := by
  have hq13 := three_five_q_le a b q hq hq5 hadm
  have hD12 : D ≤ 12 := by omega
  exact star_small (by positivity) D hD1 hD12



/-- **Sum of a divisor set is dominated by `Ψ'`.**  If every element of `s` is a divisor of
    `M` and is `< D+1`, then `∑ s ≤ Ψ'_M(D)`. -/
lemma Psi_ge_sum {M D : ℕ} {s : Finset ℕ} (hsub : s ⊆ M.divisors)
    (hlt : ∀ e ∈ s, e < D + 1) :
    s.sum id ≤ Psi M (D + 1) := by
  unfold Psi
  have h1 : s.sum (fun d => if d < D + 1 then d else 0) = s.sum id :=
    Finset.sum_congr rfl (fun e he => if_pos (hlt e he))
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)

/-- `15 | M` from `3 | M` and `5 | M`. -/
lemma fifteen_dvd {M : ℕ} (h3 : 3 ∣ M) (h5 : 5 ∣ M) : 15 ∣ M := by
  have hcop : Nat.Coprime 3 5 := by decide
  rw [show (15 : ℕ) = 3 * 5 by norm_num]
  exact hcop.mul_dvd_of_dvd_of_dvd h3 h5

/-- `21 | M` from `3 | M` and `7 | M`. -/
lemma twentyone_dvd {M : ℕ} (h3 : 3 ∣ M) (h7 : 7 ∣ M) : 21 ∣ M := by
  have hcop : Nat.Coprime 3 7 := by decide
  rw [show (21 : ℕ) = 3 * 7 by norm_num]
  exact hcop.mul_dvd_of_dvd_of_dvd h3 h7

/-- **Grace with `3 | M`.**  `M ≠ 0`, `3 | M`, `1 ≤ D ≤ 14` ⟹ `Ψ'_M(D) ≥ 2D − 24`
    (`Ψ' ≥ 1+3 = 4` from the divisors `1,3`). -/
theorem star_3 {M : ℕ} (hM : M ≠ 0) (h3 : 3 ∣ M) (D : ℕ) (hD1 : 1 ≤ D) (hD14 : D ≤ 14) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  have hone : (1 : ℕ) ∈ M.divisors := by rw [Nat.mem_divisors]; exact ⟨one_dvd M, hM⟩
  by_cases hD2 : D ≤ 2
  · have hsub : ({1} : Finset ℕ) ⊆ M.divisors := by
      intro e he; rw [Finset.mem_singleton] at he; rwa [he]
    have hlt : ∀ e ∈ ({1} : Finset ℕ), e < D + 1 := by
      intro e he; rw [Finset.mem_singleton] at he; omega
    have hsum : ({1} : Finset ℕ).sum id = 1 := by decide
    have := Psi_ge_sum hsub hlt
    rw [hsum] at this
    have : (1 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
    omega
  · push Not at hD2
    have hsub : ({1, 3} : Finset ℕ) ⊆ M.divisors := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Nat.mem_divisors]
      rcases he with rfl | rfl
      · exact ⟨one_dvd M, hM⟩
      · exact ⟨h3, hM⟩
    have hlt : ∀ e ∈ ({1, 3} : Finset ℕ), e < D + 1 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> omega
    have hsum : ({1, 3} : Finset ℕ).sum id = 4 := by decide
    have := Psi_ge_sum hsub hlt
    rw [hsum] at this
    have : (4 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
    omega

/-- **Grace with `3 | M`, `5 | M`.**  For a divisor `D | M` with `1 ≤ D ≤ 31`,
    `Ψ'_M(D) ≥ 2D − 24`. -/
theorem star_3_5 {M D : ℕ} (hM : M ≠ 0) (h3 : 3 ∣ M) (h5 : 5 ∣ M) (hD : D ∣ M)
    (hD1 : 1 ≤ D) (hD31 : D ≤ 31) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  by_cases hD14 : D ≤ 14
  · exact star_3 hM h3 D hD1 hD14
  · push Not at hD14
    have h15 : 15 ∣ M := fifteen_dvd h3 h5
    by_cases hD24 : D ≤ 24
    · -- 15 ≤ D ≤ 24 : {1,3,5,15} gives 24 ≥ 2D−24
      have hsub : ({1, 3, 5, 15} : Finset ℕ) ⊆ M.divisors := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Nat.mem_divisors]
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, hM⟩
        · exact ⟨h3, hM⟩
        · exact ⟨h5, hM⟩
        · exact ⟨h15, hM⟩
      have hlt : ∀ e ∈ ({1, 3, 5, 15} : Finset ℕ), e < D + 1 := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> omega
      have hsum : ({1, 3, 5, 15} : Finset ℕ).sum id = 24 := by decide
      have := Psi_ge_sum hsub hlt
      rw [hsum] at this
      have : (24 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
      omega
    · -- 25 ≤ D ≤ 31, D | M, D odd ⟹ D ∈ {25,27,29}; {1,3,5,15,D} gives 24+D ≥ 49
      push Not at hD24
      have hsub : ({1, 3, 5, 15, D} : Finset ℕ) ⊆ M.divisors := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Nat.mem_divisors]
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨one_dvd M, hM⟩
        · exact ⟨h3, hM⟩
        · exact ⟨h5, hM⟩
        · exact ⟨h15, hM⟩
        · exact ⟨hD, hM⟩
      have hne : D ∉ ({1, 3, 5, 15} : Finset ℕ) := by
        intro hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with h | h | h | h <;> omega
      have hsum : ({1, 3, 5, 15, D} : Finset ℕ).sum id = 24 + D := by
        have hset : ({1, 3, 5, 15, D} : Finset ℕ) = insert D ({1, 3, 5, 15} : Finset ℕ) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hset, Finset.sum_insert hne]
        rw [show ({1, 3, 5, 15} : Finset ℕ).sum id = 24 by decide]
        exact Nat.add_comm D 24
      have hlt : ∀ e ∈ ({1, 3, 5, 15, D} : Finset ℕ), e < D + 1 := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
      have := Psi_ge_sum hsub hlt
      rw [hsum] at this
      have : ((24 + D : ℕ) : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
      push_cast at this
      omega


/-- **Grace with `3 | M`, `7 | M`.**  `1 ≤ D ≤ 17` ⟹ `Ψ'_M(D) ≥ 2D − 24`. -/
theorem star_3_7 {M : ℕ} (hM : M ≠ 0) (h3 : 3 ∣ M) (h7 : 7 ∣ M) (D : ℕ)
    (hD1 : 1 ≤ D) (hD17 : D ≤ 17) :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) := by
  by_cases hD14 : D ≤ 14
  · exact star_3 hM h3 D hD1 hD14
  · push Not at hD14
    have hsub : ({1, 3, 7} : Finset ℕ) ⊆ M.divisors := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Nat.mem_divisors]
      rcases he with rfl | rfl | rfl
      · exact ⟨one_dvd M, hM⟩
      · exact ⟨h3, hM⟩
      · exact ⟨h7, hM⟩
    have hlt : ∀ e ∈ ({1, 3, 7} : Finset ℕ), e < D + 1 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> omega
    have hsum : ({1, 3, 7} : Finset ℕ).sum id = 11 := by decide
    have := Psi_ge_sum hsub hlt
    rw [hsum] at this
    have : (11 : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast this
    omega

/-- **`ω=3`, `5 | M` branch.**  Admissible `M` (given `3 | M`, `5 | M`, prime `q' ≤ 31`) has
    the 24-grace target at every divisor `D | M`, `D < q'`. -/
theorem omega3_star_5 {M q' D : ℕ} (hM : M ≠ 0) (h3 : 3 ∣ M) (h5 : 5 ∣ M) (hD : D ∣ M)
    (hD1 : 1 ≤ D) (hq'31 : q' ≤ 31) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) :=
  star_3_5 hM h3 h5 hD hD1 (by omega)

/-- **`ω=3`, `7 | M` branch.**  Same, with `q' ≤ 17`. -/
theorem omega3_star_7 {M q' D : ℕ} (hM : M ≠ 0) (h3 : 3 ∣ M) (h7 : 7 ∣ M) (_hD : D ∣ M)
    (hD1 : 1 ≤ D) (hq'17 : q' ≤ 17) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi M (D + 1) : ℤ) :=
  star_3_7 hM h3 h7 D hD1 (by omega)


/-- `x/(x−1)` is antitone for `x ≥ 2`: `n ≤ p` ⟹ `p/(p−1) ≤ n/(n−1)`. -/
lemma ratio_le {p n : ℕ} (hn1 : 2 ≤ n) (hnp : n ≤ p) :
    (p : ℚ) / (p - 1) ≤ (n : ℚ) / (n - 1) := by
  have hp2 : 2 ≤ p := le_trans hn1 hnp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have h : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hn1' : (0 : ℚ) < (n : ℚ) - 1 := by
    have h : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  rw [div_le_div_iff₀ hp1 hn1']
  have hnpq : (n : ℚ) ≤ (p : ℚ) := by exact_mod_cast hnp
  nlinarith [hnpq]

/-- `2q/(q+1) < I` form of admissibility is `2 − 2/(q+1) < I`. -/
lemma adm_iff (q : ℕ) (I : ℚ) :
    2 * (q : ℚ) / (q + 1) < I ↔ 2 - 2 / ((q : ℚ) + 1) < I := by
  have h1 : (2 : ℚ) * (q : ℚ) / (q + 1) = 2 * (q : ℚ) / ((q : ℚ) + 1) := by norm_num
  have h2 : (2 : ℚ) - 2 / ((q : ℚ) + 1) = 2 * (q : ℚ) / ((q : ℚ) + 1) := by
    have hq1 : ((q : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [h1, h2]

/-- **`ω=3` forces `p_min = 3`.**  `M = p^a q^b r^c` with `5 ≤ p < q < r` primes is not
    admissible: `I(M) ≤ (5/4)(7/6)(11/10) = 77/48 < 13/7 ≤ 2q'/(q'+1) < I(M)`. -/
theorem three_prime_pmin (p q r a b c q' : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p < q) (hqr : q < r) (hp5 : 5 ≤ p)
    (hq' : Nat.Prime q') (hq'gt : r < q')
    (hadm : 2 - (sigma (p ^ a * q ^ b * r ^ c) : ℚ) / (p ^ a * q ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    False := by
  have hpq_cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hq.eq_one_or_self_of_dvd p hdvd with h | h
    · exact hp.ne_one h
    · omega)
  have hpr_cop : p.Coprime r := hp.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd p hdvd with h | h
    · exact hp.ne_one h
    · omega)
  have hqr_cop : q.Coprime r := hq.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd q hdvd with h | h
    · exact hq.ne_one h
    · omega)
  have hcop1 : (p ^ a).Coprime (q ^ b) := Nat.Coprime.pow a b hpq_cop
  have hcop2 : (p ^ a * q ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c hpr_cop, Nat.Coprime.pow b c hqr_cop⟩
  have hq7 : 7 ≤ q := by
    have hodd : Odd q := hq.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hr11 : 11 ≤ r := by
    have hr9 : r ≠ 9 := by rintro rfl; norm_num at hr
    have hodd : Odd r := hr.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hq'13 : 13 ≤ q' := by
    have hodd : Odd q' := hq'.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  -- I(M) ≤ (p/(p-1))(q/(q-1))(r/(r-1)) ≤ (5/4)(7/6)(11/10) = 77/48
  have hI_le : (sigma (p ^ a * q ^ b * r ^ c) : ℚ) / (p ^ a * q ^ b * r ^ c : ℚ) ≤ 77 / 48 := by
    have heq : (sigma (p ^ a * q ^ b * r ^ c) : ℚ) / (p ^ a * q ^ b * r ^ c : ℚ)
        = ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (p : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (q : ℚ) ^ b ≠ 0 := by positivity
      have h3 : (r : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have h1 : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ (p : ℚ) / (p - 1) :=
      sigma_prime_pow_div_le p a hp (by omega)
    have h2 : (sigma (q ^ b) : ℚ) / (q ^ b : ℚ) ≤ (q : ℚ) / (q - 1) :=
      sigma_prime_pow_div_le q b hq (by omega)
    have h3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have hp54 : (p : ℚ) / (p - 1) ≤ 5 / 4 := by
      have h := ratio_le (p := p) (n := 5) (by norm_num) hp5
      norm_num at h
      exact h
    have hq76 : (q : ℚ) / (q - 1) ≤ 7 / 6 := by
      have h := ratio_le (p := q) (n := 7) (by norm_num) hq7
      norm_num at h
      exact h
    have hr1110 : (r : ℚ) / (r - 1) ≤ 11 / 10 := by
      have h := ratio_le (p := r) (n := 11) (by norm_num) hr11
      norm_num at h
      exact h
    have hq0 : (0:ℚ) ≤ (sigma (q ^ b) : ℚ) / (q ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12 : ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
        ≤ (5 / 4) * (7 / 6) :=
      mul_le_mul (le_trans h1 hp54) (le_trans h2 hq76) hq0 (by norm_num)
    calc ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((5 / 4) * (7 / 6)) * (11 / 10) :=
          mul_le_mul h12 (le_trans h3 hr1110) hr0 (by norm_num)
      _ = 77 / 48 := by norm_num
  -- admissibility lower bound: 2 − 2/(q'+1) ≥ 13/7
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (13 : ℚ) / 7 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 7 := by
      rw [div_le_iff₀ hq'1]
      have : (14 : ℚ) ≤ (q' : ℚ) + 1 := by exact_mod_cast (by omega : 14 ≤ q' + 1)
      linarith
    linarith
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hI_gt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (p ^ a * q ^ b * r ^ c) : ℚ) / (p ^ a * q ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have : (13 : ℚ) / 7
      < (sigma (p ^ a * q ^ b * r ^ c) : ℚ) / (p ^ a * q ^ b * r ^ c : ℚ) :=
    lt_of_le_of_lt hlow hI_gt
  linarith [hI_le, this]


/-- **`ω=3`: the second prime is `≤ 7`.**  `M = 3^a q^b r^c` with `11 ≤ q < r` primes is not
    admissible: `I(M) ≤ (3/2)(11/10)(13/12) = 143/80 < 17/9 ≤ 2q'/(q'+1) < I(M)`.  Combined
    with `three_prime_pmin` this gives `p_min = 3` and second prime `q ∈ {5,7}`. -/
theorem three_prime_second (q r a b c q' : ℕ)
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q < r) (hq11 : 11 ≤ q)
    (hq' : Nat.Prime q') (hq'gt : r < q')
    (hadm : 2 - (sigma (3 ^ a * q ^ b * r ^ c) : ℚ) / (3 ^ a * q ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    False := by
  have h3 : Nat.Prime 3 := by norm_num
  have h3q_cop : (3 : ℕ).Coprime q := h3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · omega)
  have h3r_cop : (3 : ℕ).Coprime r := h3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · omega)
  have hqr_cop : q.Coprime r := hq.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd q hdvd with h | h
    · exact hq.ne_one h
    · omega)
  have hcop1 : (3 ^ a).Coprime (q ^ b) := Nat.Coprime.pow a b h3q_cop
  have hcop2 : (3 ^ a * q ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c h3r_cop, Nat.Coprime.pow b c hqr_cop⟩
  have hr13 : 13 ≤ r := by
    have hodd : Odd r := hr.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hq'17 : 17 ≤ q' := by
    have hq'15 : q' ≠ 15 := by rintro rfl; norm_num at hq'
    have hodd : Odd q' := hq'.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hI_le : (sigma (3 ^ a * q ^ b * r ^ c) : ℚ) / (3 ^ a * q ^ b * r ^ c : ℚ) ≤ 143 / 80 := by
    have heq : (sigma (3 ^ a * q ^ b * r ^ c) : ℚ) / (3 ^ a * q ^ b * r ^ c : ℚ)
        = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (q : ℚ) ^ b ≠ 0 := by positivity
      have h3 : (r : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have h1 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ (3 : ℚ) / (3 - 1) :=
      sigma_prime_pow_div_le 3 a h3 (by norm_num)
    have h2 : (sigma (q ^ b) : ℚ) / (q ^ b : ℚ) ≤ (q : ℚ) / (q - 1) :=
      sigma_prime_pow_div_le q b hq (by omega)
    have h3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have h32 : (3 : ℚ) / (3 - 1) ≤ 3 / 2 := by norm_num
    have hq1110 : (q : ℚ) / (q - 1) ≤ 11 / 10 := by
      have h := ratio_le (p := q) (n := 11) (by norm_num) hq11
      norm_num at h; exact h
    have hr1312 : (r : ℚ) / (r - 1) ≤ 13 / 12 := by
      have h := ratio_le (p := r) (n := 13) (by norm_num) hr13
      norm_num at h; exact h
    have hq0 : (0:ℚ) ≤ (sigma (q ^ b) : ℚ) / (q ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
        ≤ (3 / 2) * (11 / 10) :=
      mul_le_mul (le_trans h1 h32) (le_trans h2 hq1110) hq0 (by norm_num)
    calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (q ^ b) : ℚ) / (q ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((3 / 2) * (11 / 10)) * (13 / 12) :=
          mul_le_mul h12 (le_trans h3 hr1312) hr0 (by norm_num)
      _ = 143 / 80 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (17 : ℚ) / 9 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 9 := by
      rw [div_le_iff₀ hq'1]
      have : (18 : ℚ) ≤ (q' : ℚ) + 1 := by exact_mod_cast (by omega : 18 ≤ q' + 1)
      linarith
    linarith
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hI_gt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ a * q ^ b * r ^ c) : ℚ) / (3 ^ a * q ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have : (17 : ℚ) / 9
      < (sigma (3 ^ a * q ^ b * r ^ c) : ℚ) / (3 ^ a * q ^ b * r ^ c : ℚ) :=
    lt_of_le_of_lt hlow hI_gt
  linarith [hI_le, this]


/-- **`(3,5,r)` bound.**  `M = 3^a 5^b r^c` with `r ≥ 31` prime is not admissible:
    `I(M) ≤ (3/2)(5/4)(31/30) = 31/16 < 37/19 ≤ 2q'/(q'+1) < I(M)` (as `q' ≥ 37`). -/
theorem three_five_r_le_29 (r a b c q' : ℕ) (hr : Nat.Prime r) (hr31 : 31 ≤ r)
    (hq' : Nat.Prime q') (hq'gt : r < q')
    (hadm : 2 - (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    False := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h35_cop : (3 : ℕ).Coprime 5 := by decide
  have h3r_cop : (3 : ℕ).Coprime r := h3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
  have h5r_cop : (5 : ℕ).Coprime r := h5.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega)
  have hcop1 : (3 ^ a).Coprime (5 ^ b) := Nat.Coprime.pow a b h35_cop
  have hcop2 : (3 ^ a * 5 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c h3r_cop, Nat.Coprime.pow b c h5r_cop⟩
  have hq'37 : 37 ≤ q' := by
    have hq'33 : q' ≠ 33 := by rintro rfl; norm_num at hq'
    have hq'35 : q' ≠ 35 := by rintro rfl; norm_num at hq'
    have hodd : Odd q' := hq'.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hI_le : (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ) ≤ 31 / 16 := by
    have heq : (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ)
        = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (5 : ℚ) ^ b ≠ 0 := by positivity
      have h3 : (r : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have h1 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ (3 : ℚ) / (3 - 1) :=
      sigma_prime_pow_div_le 3 a h3 (by norm_num)
    have h2 : (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) ≤ (5 : ℚ) / (5 - 1) :=
      sigma_prime_pow_div_le 5 b h5 (by norm_num)
    have h3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have h32 : (3 : ℚ) / (3 - 1) ≤ 3 / 2 := by norm_num
    have h54 : (5 : ℚ) / (5 - 1) ≤ 5 / 4 := by norm_num
    have hr3130 : (r : ℚ) / (r - 1) ≤ 31 / 30 := by
      have h := ratio_le (p := r) (n := 31) (by norm_num) hr31
      norm_num at h; exact h
    have h50 : (0:ℚ) ≤ (sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
        ≤ (3 / 2) * (5 / 4) :=
      mul_le_mul (le_trans h1 h32) (le_trans h2 h54) h50 (by norm_num)
    calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (5 ^ b) : ℚ) / (5 ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((3 / 2) * (5 / 4)) * (31 / 30) :=
          mul_le_mul h12 (le_trans h3 hr3130) hr0 (by norm_num)
      _ = 31 / 16 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (37 : ℚ) / 19 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 19 := by
      rw [div_le_iff₀ hq'1]
      have : (38 : ℚ) ≤ (q' : ℚ) + 1 := by exact_mod_cast (by omega : 38 ≤ q' + 1)
      linarith
    linarith
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hI_gt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have : (37 : ℚ) / 19
      < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℚ) / (3 ^ a * 5 ^ b * r ^ c : ℚ) :=
    lt_of_le_of_lt hlow hI_gt
  linarith [hI_le, this]

/-- **`(3,7,r)` bound.**  `M = 3^a 7^b r^c` with `r ≥ 17` prime is not admissible:
    `I(M) ≤ (3/2)(7/6)(17/16) = 119/64 < 19/10 ≤ 2q'/(q'+1) < I(M)` (as `q' ≥ 19`). -/
theorem three_seven_r_le_13 (r a b c q' : ℕ) (hr : Nat.Prime r) (hr17 : 17 ≤ r)
    (hq' : Nat.Prime q') (hq'gt : r < q')
    (hadm : 2 - (sigma (3 ^ a * 7 ^ b * r ^ c) : ℚ) / (3 ^ a * 7 ^ b * r ^ c : ℚ)
              < 2 / (q' + 1)) :
    False := by
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h37_cop : (3 : ℕ).Coprime 7 := by decide
  have h3r_cop : (3 : ℕ).Coprime r := h3.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega)
  have h7r_cop : (7 : ℕ).Coprime r := h7.coprime_iff_not_dvd.mpr (by
    intro hdvd; rcases hr.eq_one_or_self_of_dvd 7 hdvd with h | h <;> omega)
  have hcop1 : (3 ^ a).Coprime (7 ^ b) := Nat.Coprime.pow a b h37_cop
  have hcop2 : (3 ^ a * 7 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c h3r_cop, Nat.Coprime.pow b c h7r_cop⟩
  have hq'19 : 19 ≤ q' := by
    have hodd : Odd q' := hq'.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hI_le : (sigma (3 ^ a * 7 ^ b * r ^ c) : ℚ) / (3 ^ a * 7 ^ b * r ^ c : ℚ) ≤ 119 / 64 := by
    have heq : (sigma (3 ^ a * 7 ^ b * r ^ c) : ℚ) / (3 ^ a * 7 ^ b * r ^ c : ℚ)
        = ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
          * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
      push_cast
      have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
      have h2 : (7 : ℚ) ^ b ≠ 0 := by positivity
      have h3 : (r : ℚ) ^ c ≠ 0 := by positivity
      field_simp
    rw [heq]
    have h1 : (sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ) ≤ (3 : ℚ) / (3 - 1) :=
      sigma_prime_pow_div_le 3 a h3 (by norm_num)
    have h2 : (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) ≤ (7 : ℚ) / (7 - 1) :=
      sigma_prime_pow_div_le 7 b h7 (by norm_num)
    have h3 : (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) ≤ (r : ℚ) / (r - 1) :=
      sigma_prime_pow_div_le r c hr (by omega)
    have h32 : (3 : ℚ) / (3 - 1) ≤ 3 / 2 := by norm_num
    have h76 : (7 : ℚ) / (7 - 1) ≤ 7 / 6 := by norm_num
    have hr1716 : (r : ℚ) / (r - 1) ≤ 17 / 16 := by
      have h := ratio_le (p := r) (n := 17) (by norm_num) hr17
      norm_num at h; exact h
    have h70 : (0:ℚ) ≤ (sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ) := by positivity
    have hr0 : (0:ℚ) ≤ (sigma (r ^ c) : ℚ) / (r ^ c : ℚ) := by positivity
    have h12 : ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
        ≤ (3 / 2) * (7 / 6) :=
      mul_le_mul (le_trans h1 h32) (le_trans h2 h76) h70 (by norm_num)
    calc ((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ))
        = (((sigma (3 ^ a) : ℚ) / (3 ^ a : ℚ)) * ((sigma (7 ^ b) : ℚ) / (7 ^ b : ℚ)))
            * ((sigma (r ^ c) : ℚ) / (r ^ c : ℚ)) := by ring
      _ ≤ ((3 / 2) * (7 / 6)) * (17 / 16) :=
          mul_le_mul h12 (le_trans h3 hr1716) hr0 (by norm_num)
      _ = 119 / 64 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hlow : (19 : ℚ) / 10 ≤ 2 - 2 / ((q' : ℚ) + 1) := by
    have hdiv : 2 / ((q' : ℚ) + 1) ≤ 1 / 10 := by
      rw [div_le_iff₀ hq'1]
      have : (20 : ℚ) ≤ (q' : ℚ) + 1 := by exact_mod_cast (by omega : 20 ≤ q' + 1)
      linarith
    linarith
  have hcast : (2 : ℚ) / (q' + 1) = 2 / ((q' : ℚ) + 1) := by norm_num
  have hI_gt : 2 - 2 / ((q' : ℚ) + 1)
      < (sigma (3 ^ a * 7 ^ b * r ^ c) : ℚ) / (3 ^ a * 7 ^ b * r ^ c : ℚ) := by
    linarith [hadm, hcast]
  have : (19 : ℚ) / 10
      < (sigma (3 ^ a * 7 ^ b * r ^ c) : ℚ) / (3 ^ a * 7 ^ b * r ^ c : ℚ) :=
    lt_of_le_of_lt hlow hI_gt
  linarith [hI_le, this]


/-- **Base case `A = 15` (`ω(M)=3`).**  `M = 15·p^a`, `p ≥ 7` prime.  Then
    `I(M) = (8/5)(σ(p^a)/p^a) ≤ (8/5)(p/(p−1)) ≤ 28/15`, so admissibility forces `q' ≤ 13`;
    hence every relevant divisor satisfies `D ≤ 12`, and `star_small` gives `(★)`. -/
theorem base_15 (p a q' D : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (_hq' : Nat.Prime q') (_hq'gt : p < q')
    (hadm : 2 * (q' : ℚ) / (q' + 1) < (sigma (15 * p ^ a) : ℚ) / (15 * p ^ a : ℚ))
    (_hD : D ∣ 15 * p ^ a) (hD1 : 1 ≤ D) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (15 * p ^ a) (D + 1) : ℤ) := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have h3p : ¬ 3 ∣ p := by
    intro h; rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
  have h5p : ¬ 5 ∣ p := by
    intro h; rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h1 <;> omega
  have hcop15 : (15 : ℕ).Coprime p := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.coprime_mul_iff_left]
    exact ⟨hp3.coprime_iff_not_dvd.mpr h3p, hp5.coprime_iff_not_dvd.mpr h5p⟩
  have hcop : (15 : ℕ).Coprime (p ^ a) := by
    have h := Nat.Coprime.pow 1 a hcop15
    simpa using h
  have hσ15 : sigma 15 = 24 := by decide
  have hI_le : (sigma (15 * p ^ a) : ℚ) / (15 * p ^ a : ℚ) ≤ 28 / 15 := by
    have heq : (sigma (15 * p ^ a) : ℚ) / (15 * p ^ a : ℚ)
        = ((sigma 15 : ℚ) / 15) * ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) := by
      rw [sigma_mul_of_coprime hcop]
      push_cast
      have h1 : (15 : ℚ) ≠ 0 := by norm_num
      have h2 : (p : ℚ) ^ a ≠ 0 := by positivity
      field_simp
    rw [heq, hσ15]
    have hsp : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ (p : ℚ) / (p - 1) :=
      sigma_prime_pow_div_le p a hp (by omega)
    have hp76 : (p : ℚ) / (p - 1) ≤ 7 / 6 := by
      have h := ratio_le (p := p) (n := 7) (by norm_num) hp7
      norm_num at h; exact h
    calc ((24 : ℚ) / 15) * ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ))
        ≤ ((24 : ℚ) / 15) * (7 / 6) :=
          mul_le_mul_of_nonneg_left (le_trans hsp hp76) (by norm_num)
      _ = 28 / 15 := by norm_num
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) * (q' : ℚ) / (q' + 1) = 2 * (q' : ℚ) / ((q' : ℚ) + 1) := by norm_num
  have hlt : 2 * (q' : ℚ) / ((q' : ℚ) + 1) < 28 / 15 := by
    rw [← hcast]; exact lt_of_lt_of_le hadm hI_le
  have hcross : 2 * (q' : ℚ) < (28 / 15) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hlt
  have hq'14 : (q' : ℚ) < 14 := by nlinarith
  have hq'13 : q' ≤ 13 := by
    have : q' < 14 := by exact_mod_cast hq'14
    omega
  have hD12 : D ≤ 12 := by omega
  exact star_small (by positivity) D hD1 hD12


/-- **General base case.**  `M = A·p^a` with `A.Coprime p` and `σ(A)/A · p/(p−1) ≤ 605/324`
    (satisfied by the lifting cofactors `A ∈ {3,9,15,27,81}` with `p > p_max(A)`).
    Then `I(M) ≤ 605/324`, so admissibility forces `q' ≤ 13`, hence `D ≤ 12` and
    `star_small` gives `(★)`. -/
theorem base_case_star (A p a q' D : ℕ) (hA : A ≠ 0) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hcop : A.Coprime p)
    (hI : (sigma A : ℚ) / A * ((p : ℚ) / (p - 1)) ≤ 605 / 324)
    (hq' : Nat.Prime q') (hq'gt : p < q')
    (hadm : 2 * (q' : ℚ) / (q' + 1) < (sigma (A * p ^ a) : ℚ) / (A * p ^ a : ℚ))
    (_hD : D ∣ A * p ^ a) (hD1 : 1 ≤ D) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (A * p ^ a) (D + 1) : ℤ) := by
  have hcop' : A.Coprime (p ^ a) := by
    have h := Nat.Coprime.pow 1 a hcop
    simpa using h
  have hI_le : (sigma (A * p ^ a) : ℚ) / (A * p ^ a : ℚ) ≤ 605 / 324 := by
    have heq : (sigma (A * p ^ a) : ℚ) / (A * p ^ a : ℚ)
        = ((sigma A : ℚ) / A) * ((sigma (p ^ a) : ℚ) / (p ^ a : ℚ)) := by
      rw [sigma_mul_of_coprime hcop']
      push_cast
      have h1 : (A : ℚ) ≠ 0 := by exact_mod_cast hA
      have h2 : (p : ℚ) ^ a ≠ 0 := by positivity
      field_simp
    rw [heq]
    have hsp : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) ≤ (p : ℚ) / (p - 1) :=
      sigma_prime_pow_div_le p a hp hp3
    exact le_trans (mul_le_mul_of_nonneg_left hsp (by positivity)) hI
  have hq'1 : (0 : ℚ) < (q' : ℚ) + 1 := by positivity
  have hcast : (2 : ℚ) * (q' : ℚ) / (q' + 1) = 2 * (q' : ℚ) / ((q' : ℚ) + 1) := by norm_num
  have hlt : 2 * (q' : ℚ) / ((q' : ℚ) + 1) < 605 / 324 := by
    rw [← hcast]; exact lt_of_lt_of_le hadm hI_le
  have hcross : 2 * (q' : ℚ) < (605 / 324) * ((q' : ℚ) + 1) := (div_lt_iff₀ hq'1).mp hlt
  have hq'15 : (q' : ℚ) < 15 := by nlinarith
  have hq'13 : q' ≤ 13 := by
    have hle : q' ≤ 14 := by
      have h : q' < 15 := by exact_mod_cast hq'15
      omega
    have hne : q' ≠ 14 := by rintro rfl; norm_num at hq'
    omega
  have hD12 : D ≤ 12 := by omega
  exact star_small (mul_ne_zero hA (pow_ne_zero a hp.ne_zero)) D hD1 hD12


/-- `(3^k).Coprime p` for a prime `p ≥ 5`. -/
lemma pow3_coprime (k p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) : (3 ^ k).Coprime p := by
  have h3 : Nat.Prime 3 := by norm_num
  have h3p : ¬ p ∣ 3 := by
    intro h; rcases h3.eq_one_or_self_of_dvd p h with h1 | h1 <;> omega
  have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr h3p
  have h := Nat.Coprime.pow k 1 hcop.symm
  simpa using h

/-- Base case `A = 3` (`M = 3·p^a`, `p ≥ 5`). -/
theorem base_3 (p a q' D : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hq' : Nat.Prime q') (hq'gt : p < q')
    (hadm : 2 * (q' : ℚ) / (q' + 1) < (sigma (3 * p ^ a) : ℚ) / (3 * p ^ a : ℚ))
    (hD : D ∣ 3 * p ^ a) (hD1 : 1 ≤ D) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (3 * p ^ a) (D + 1) : ℤ) := by
  refine base_case_star 3 p a q' D (by norm_num) hp (by omega) (by simpa using pow3_coprime 1 p hp hp5) ?_
    hq' hq'gt hadm hD hD1 hDq
  have hp54 : (p : ℚ) / (p - 1) ≤ 5 / 4 := by
    have h := ratio_le (p := p) (n := 5) (by norm_num) hp5
    norm_num at h; exact h
  rw [show sigma 3 = 4 by decide]
  calc ((4 : ℚ) / 3) * ((p : ℚ) / (p - 1)) ≤ (4 / 3) * (5 / 4) :=
        mul_le_mul_of_nonneg_left hp54 (by norm_num)
    _ = 5 / 3 := by norm_num
    _ ≤ 605 / 324 := by norm_num

/-- Base case `A = 9` (`M = 9·p^a`, `p ≥ 5`). -/
theorem base_9 (p a q' D : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hq' : Nat.Prime q') (hq'gt : p < q')
    (hadm : 2 * (q' : ℚ) / (q' + 1) < (sigma (9 * p ^ a) : ℚ) / (9 * p ^ a : ℚ))
    (hD : D ∣ 9 * p ^ a) (hD1 : 1 ≤ D) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (9 * p ^ a) (D + 1) : ℤ) := by
  refine base_case_star 9 p a q' D (by norm_num) hp (by omega) (by simpa using pow3_coprime 2 p hp hp5) ?_
    hq' hq'gt hadm hD hD1 hDq
  have hp54 : (p : ℚ) / (p - 1) ≤ 5 / 4 := by
    have h := ratio_le (p := p) (n := 5) (by norm_num) hp5
    norm_num at h; exact h
  rw [show sigma 9 = 13 by decide]
  calc ((13 : ℚ) / 9) * ((p : ℚ) / (p - 1)) ≤ (13 / 9) * (5 / 4) :=
        mul_le_mul_of_nonneg_left hp54 (by norm_num)
    _ = 65 / 36 := by norm_num
    _ ≤ 605 / 324 := by norm_num

/-- Base case `A = 27` (`M = 27·p^a`, `p ≥ 5`). -/
theorem base_27 (p a q' D : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hq' : Nat.Prime q') (hq'gt : p < q')
    (hadm : 2 * (q' : ℚ) / (q' + 1) < (sigma (27 * p ^ a) : ℚ) / (27 * p ^ a : ℚ))
    (hD : D ∣ 27 * p ^ a) (hD1 : 1 ≤ D) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (27 * p ^ a) (D + 1) : ℤ) := by
  refine base_case_star 27 p a q' D (by norm_num) hp (by omega) (by simpa using pow3_coprime 3 p hp hp5) ?_
    hq' hq'gt hadm hD hD1 hDq
  have hp54 : (p : ℚ) / (p - 1) ≤ 5 / 4 := by
    have h := ratio_le (p := p) (n := 5) (by norm_num) hp5
    norm_num at h; exact h
  rw [show sigma 27 = 40 by decide]
  calc ((40 : ℚ) / 27) * ((p : ℚ) / (p - 1)) ≤ (40 / 27) * (5 / 4) :=
        mul_le_mul_of_nonneg_left hp54 (by norm_num)
    _ = 50 / 27 := by norm_num
    _ ≤ 605 / 324 := by norm_num

/-- Base case `A = 81` (`M = 81·p^a`, `p ≥ 5`). -/
theorem base_81 (p a q' D : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hq' : Nat.Prime q') (hq'gt : p < q')
    (hadm : 2 * (q' : ℚ) / (q' + 1) < (sigma (81 * p ^ a) : ℚ) / (81 * p ^ a : ℚ))
    (hD : D ∣ 81 * p ^ a) (hD1 : 1 ≤ D) (hDq : D < q') :
    (2 * D : ℤ) - 24 ≤ (Psi (81 * p ^ a) (D + 1) : ℤ) := by
  refine base_case_star 81 p a q' D (by norm_num) hp (by omega) (by simpa using pow3_coprime 4 p hp hp5) ?_
    hq' hq'gt hadm hD hD1 hDq
  have hp54 : (p : ℚ) / (p - 1) ≤ 5 / 4 := by
    have h := ratio_le (p := p) (n := 5) (by norm_num) hp5
    norm_num at h; exact h
  rw [show sigma 81 = 121 by decide]
  calc ((121 : ℚ) / 81) * ((p : ℚ) / (p - 1)) ≤ (121 / 81) * (5 / 4) :=
        mul_le_mul_of_nonneg_left hp54 (by norm_num)
    _ = 605 / 324 := by norm_num
    _ ≤ 605 / 324 := le_refl _

end Erdos470
