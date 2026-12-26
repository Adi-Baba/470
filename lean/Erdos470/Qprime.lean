import Erdos470.MasterEq
import Erdos470.BetaA1
import Mathlib.Tactic.LinearCombination

/-!
Wave-2 W-D scratch: q-prime (`2m-1` prime) components for Lemma42_RE.
Imports integrated `Erdos470.MasterEq` / `Erdos470.BetaA1`; project tree untouched.
-/
namespace Erdos470

/-- If `2m-1` is prime and `m ≥ 3`, then `m % 3 ≠ 2` (else `3 ∣ 2m-1`, forcing `2m-1 = 3`). -/
theorem qprime_mod_three_ne_two {m : ℕ} (hm : 3 ≤ m) (hq : (2 * m - 1).Prime) :
    m % 3 ≠ 2 := by
  intro hmod
  have hdiv : (3 : ℕ) ∣ (2 * m - 1) := by omega
  have heq : 3 = 2 * m - 1 :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdiv
  omega

/-- RE + q-prime: `m % 3 = 1`. -/
theorem qprime_m_mod_three_eq_one {m : ℕ} (hm : 3 ≤ m) (hq : (2 * m - 1).Prime)
    (h3m : ¬ (3 : ℕ) ∣ m) : m % 3 = 1 := by
  have hne := qprime_mod_three_ne_two hm hq
  have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  have hne0 : m % 3 ≠ 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3m
    exact h3m
  omega

/-- Generic coprime-split gcd filter: for `M = u * v` coprime, `gcd(σ(u), 2m-1) ∣ r`.
This is the `gcdAB_dvd_r` argument of `MasterEq` with the `3^a` split replaced by an
arbitrary coprime split; applied to `u = p^e` (exact prime power) it gives
`gcd(σ(p^e), 2m-1) ∣ r` for every `p ∣ M`. -/
theorem gcd_sigma_dvd_r_of_coprime_mul {u v r m : ℕ} (hcop : Nat.Coprime u v)
    (h : QuasiMiss (u * v) r m) :
    Nat.gcd (sigma u) (2 * m - 1) ∣ r := by
  obtain ⟨hMne, heq⟩ := h
  have hsig : sigma (u * v) = sigma u * sigma v := sigma_mul_of_coprime hcop
  rw [hsig] at heq
  have hkey : (m * sigma u) * sigma v = ((2 * m - 1) * u) * v + r := by
    have h2 := heq
    ring_nf at h2 ⊢
    linarith [h2]
  have hdvd : Nat.gcd (m * sigma u) ((2 * m - 1) * u)
      ∣ (m * sigma u) * sigma v :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hdvd2 : Nat.gcd (m * sigma u) ((2 * m - 1) * u)
      ∣ ((2 * m - 1) * u) * v :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hkey] at hdvd
  have hdvd_r : Nat.gcd (m * sigma u) ((2 * m - 1) * u) ∣ r := by
    simpa using Nat.dvd_sub hdvd hdvd2
  have hle : Nat.gcd (sigma u) (2 * m - 1)
      ∣ Nat.gcd (m * sigma u) ((2 * m - 1) * u) := by
    rw [Nat.dvd_gcd_iff]
    constructor
    · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  exact dvd_trans hle hdvd_r

/-- **q-prime dichotomy, coprime-split form.** If `2m-1` is prime, `m ≥ 3`, `3 ∤ m`,
`r ∈ {1,5,7,11}`, and `2m-1 ∣ σ(u)` for a coprime split `M = u*v`, then necessarily
`(m, r, 2m-1) = (4, 7, 7)`. (The other two possibilities `q = r = 5, 11` give
`m = 3, 6`, killed by `3 ∤ m`.) -/
theorem qprime_dvd_sigma_imp_of_coprime {u v r m : ℕ} (hcop : Nat.Coprime u v)
    (h : QuasiMiss (u * v) r m) (hq : (2 * m - 1).Prime) (hm : 3 ≤ m)
    (h3m : ¬ (3 : ℕ) ∣ m) (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11)
    (hdvd : (2 * m - 1) ∣ sigma u) :
    m = 4 ∧ r = 7 ∧ 2 * m - 1 = 7 := by
  have hqr : (2 * m - 1) ∣ r := by
    have h1 : (2 * m - 1) ∣ Nat.gcd (sigma u) (2 * m - 1) :=
      Nat.dvd_gcd hdvd (dvd_refl _)
    exact dvd_trans h1 (gcd_sigma_dvd_r_of_coprime_mul hcop h)
  have hqcases : 2 * m - 1 = 5 ∨ 2 * m - 1 = 7 ∨ 2 * m - 1 = 11 := by
    rcases hr with rfl | rfl | rfl | rfl
    · have hle : 2 * m - 1 ≤ 1 := Nat.le_of_dvd (by norm_num) hqr
      have hge := hq.two_le
      omega
    · have h2 := (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hqr
      rcases h2 with h2 | h2
      · have hge := hq.two_le; omega
      · exact Or.inl h2
    · have h2 := (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hqr
      rcases h2 with h2 | h2
      · have hge := hq.two_le; omega
      · exact Or.inr (Or.inl h2)
    · have h2 := (by decide : Nat.Prime 11).eq_one_or_self_of_dvd _ hqr
      rcases h2 with h2 | h2
      · have hge := hq.two_le; omega
      · exact Or.inr (Or.inr h2)
  rcases hqcases with hq5 | hq7 | hq11
  · have hm3 : m = 3 := by omega
    subst hm3
    exact absurd (by norm_num) h3m
  · have hm4 : m = 4 := by omega
    subst hm4
    refine ⟨rfl, ?_, by norm_num⟩
    -- r is determined: hqr with m=4 gives 7 ∣ r, and r ∈ {1,5,7,11}
    rcases hr with h1 | h1 | h1 | h1 <;> simp_all
  · have hm6 : m = 6 := by omega
    subst hm6
    exact absurd (by norm_num) h3m

/-- **q-prime dichotomy for the 3-part.** Same statement with `u = 3^a`, `v = n`
(recovering the `MasterEq.gcd_sigma_three_dvd_r` filter, now with primality used). -/
theorem qprime_dvd_sigma_three_imp {a n r m : ℕ} (h : QuasiMiss (3 ^ a * n) r m)
    (hn : ¬ (3 ∣ n)) (hq : (2 * m - 1).Prime) (hm : 3 ≤ m)
    (h3m : ¬ (3 : ℕ) ∣ m) (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11)
    (hdvd : (2 * m - 1) ∣ sigma (3 ^ a)) :
    m = 4 ∧ r = 7 ∧ 2 * m - 1 = 7 := by
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn)
  exact qprime_dvd_sigma_imp_of_coprime hcop h hq hm h3m hr hdvd

/-- Case-B size bound: if `2m-1 ∣ σ(3^a)` then `2m-1 ≤ σ(3^a)`, i.e. `4m ≤ 3^(a+1)+1`. -/
theorem qprime_dvd_sigma_three_le {a m : ℕ} (hm : 1 ≤ m)
    (hdvd : (2 * m - 1) ∣ sigma (3 ^ a)) :
    4 * m ≤ 3 ^ (a + 1) + 1 := by
  have hpos : 0 < sigma (3 ^ a) :=
    sigma_pos _ (by positivity)
  have hle : 2 * m - 1 ≤ sigma (3 ^ a) := Nat.le_of_dvd hpos hdvd
  have h2 := sigma_three_pow_two_mul_nat a
  have hge : (1 : ℕ) ≤ 3 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Small values `σ(3^a)` for `a = 1,2,3,4`. -/
theorem sigma_three_pow_one : sigma (3 ^ 1) = 4 := by
  rw [sigma_prime_pow_sum Nat.prime_three]; norm_num [Finset.sum_range_succ]
theorem sigma_three_pow_two : sigma (3 ^ 2) = 13 := by
  rw [sigma_prime_pow_sum Nat.prime_three]; norm_num [Finset.sum_range_succ]
theorem sigma_three_pow_three : sigma (3 ^ 3) = 40 := by
  rw [sigma_prime_pow_sum Nat.prime_three]; norm_num [Finset.sum_range_succ]
theorem sigma_three_pow_four : sigma (3 ^ 4) = 121 := by
  rw [sigma_prime_pow_sum Nat.prime_three]; norm_num [Finset.sum_range_succ]

/-- For `a ∈ {1,2,3,4}` the Case-B alternative is impossible under RE + q-prime:
`2m-1 ∤ σ(3^a)`. (The dichotomy would force `2m-1 = 7`, but `7 ∤ σ(3^a)` for these `a`.) -/
theorem qprime_not_dvd_sigma_three_pow_small {a n r m : ℕ}
    (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4)
    (h : QuasiMiss (3 ^ a * n) r m) (hn : ¬ (3 ∣ n)) (hq : (2 * m - 1).Prime)
    (hm : 3 ≤ m) (h3m : ¬ (3 : ℕ) ∣ m)
    (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    ¬ ((2 * m - 1) ∣ sigma (3 ^ a)) := by
  intro hdvd
  obtain ⟨_, _, hq7⟩ := qprime_dvd_sigma_three_imp h hn hq hm h3m hr hdvd
  rcases ha with rfl | rfl | rfl | rfl
  · rw [sigma_three_pow_one, hq7] at hdvd; norm_num at hdvd
  · rw [sigma_three_pow_two, hq7] at hdvd; norm_num at hdvd
  · rw [sigma_three_pow_three, hq7] at hdvd; norm_num at hdvd
  · rw [sigma_three_pow_four, hq7] at hdvd; norm_num at hdvd

/-- **The `a = 3`, `ω(n) = 2` master identity in ℤ.** For `n = p^e * l^f` with distinct
primes `p, l ≠ 3`, a quasi-miss `M = 3^3 * (p^e*l^f)` satisfies, with `u = p^e`, `v = l^f`
(casted to ℤ), `G = -14pl + 54(p+l-1)`, `F = (p-1)(l-1)`:
`uv * (m*G + 27*F) = 40m*(pu + lv - 1) + r*F`.
This is the cleared-denominator form of the master equation (`MasterEq.master_general_int`
at `a = 3`, cleared by `(p-1)(l-1)` using `BetaA1.prime_pow_sigma_mul`). -/
theorem omega_two_a3_identity {p l e f r m : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l) (hm : 0 < m)
    (h : QuasiMiss (3 ^ 3 * (p ^ e * l ^ f)) r m) :
    ((p : ℤ) ^ e * (l : ℤ) ^ f)
        * ((m : ℤ) * (-14 * (p : ℤ) * (l : ℤ) + 54 * ((p : ℤ) + (l : ℤ) - 1))
          + 27 * (((p : ℤ) - 1) * ((l : ℤ) - 1)))
      = 40 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1)
        + (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
  have h3p : ¬ ((3 : ℕ) ∣ p) := by
    intro hd
    exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  have h3l : ¬ ((3 : ℕ) ∣ l) := by
    intro hd
    exact hl3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp hd).symm)
  have h3e : ¬ ((3 : ℕ) ∣ p ^ e * l ^ f) := by
    intro hd
    rcases (Nat.prime_three.dvd_mul.mp hd) with hd | hd
    · exact h3p (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
    · exact h3l (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
  have hcop27 : Nat.Coprime (3 ^ 3) (p ^ e * l ^ f) :=
    Nat.Coprime.pow_left 3 (coprime_of_prime_not_dvd Nat.prime_three h3e)
  have hcopl : Nat.Coprime (p ^ e) (l ^ f) :=
    ((Nat.coprime_primes hp hl).mpr hpl).pow e f
  have hsig : sigma (3 ^ 3 * (p ^ e * l ^ f)) = 40 * (sigma (p ^ e) * sigma (l ^ f)) := by
    rw [sigma_mul_of_coprime hcop27, sigma_three_pow_three, sigma_mul_of_coprime hcopl]
  obtain ⟨hMne, heq⟩ := h
  rw [hsig] at heq
  have heqZ : (m : ℤ) * 40 * (sigma (p ^ e) : ℤ) * (sigma (l ^ f) : ℤ)
      = (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ 3 * ((p : ℤ) ^ e * (l : ℤ) ^ f)) + (r : ℤ) := by
    have hc : ((m * (40 * (sigma (p ^ e) * sigma (l ^ f))) : ℕ) : ℤ)
        = (((2 * m - 1) * (3 ^ 3 * (p ^ e * l ^ f)) + r : ℕ) : ℤ) := by
      exact_mod_cast heq
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast at hc
    rw [hm2] at hc
    linear_combination hc
  have hgp : ((p : ℤ) - 1) * (sigma (p ^ e) : ℤ) = (p : ℤ) * (p : ℤ) ^ e - 1 := by
    have hh := prime_pow_sigma_mul hp e
    rw [pow_succ] at hh
    linear_combination hh
  have hgl : ((l : ℤ) - 1) * (sigma (l ^ f) : ℤ) = (l : ℤ) * (l : ℤ) ^ f - 1 := by
    have hh := prime_pow_sigma_mul hl f
    rw [pow_succ] at hh
    linear_combination hh
  linear_combination (((p : ℤ) - 1) * ((l : ℤ) - 1)) * heqZ
    - (40 * (m : ℤ) * ((l : ℤ) * (l : ℤ) ^ f - 1)) * hgp
    - (40 * (m : ℤ) * ((p : ℤ) - 1) * (sigma (p ^ e) : ℤ)) * hgl

/-- Positivity corollary of the `a = 3`, `ω = 2` identity: `m*G + 27*F > 0` in ℤ
(for `e, f ≥ 1`, `m ≥ 1`, so the right side is positive). This is the `A > 0` used in the
`G`-case analysis of the accompanying note. -/
theorem omega_two_a3_A_pos {p l e f r m : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hp3 : p ≠ 3) (hl3 : l ≠ 3) (hpl : p ≠ l) (_he : 0 < e) (_hf : 0 < f) (hm : 0 < m)
    (h : QuasiMiss (3 ^ 3 * (p ^ e * l ^ f)) r m) :
    0 < (m : ℤ) * (-14 * (p : ℤ) * (l : ℤ) + 54 * ((p : ℤ) + (l : ℤ) - 1))
      + 27 * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
  have hid := omega_two_a3_identity hp hl hp3 hl3 hpl hm h
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hl0 : (0 : ℤ) < (l : ℤ) := by exact_mod_cast hl.pos
  have hu : (1 : ℤ) < (p : ℤ) * (p : ℤ) ^ e := by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      calc (1 : ℤ) = 1 ^ e := by rw [one_pow]
        _ ≤ (p : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.pos) e
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [hp2, h1]
  have hv : (1 : ℤ) < (l : ℤ) * (l : ℤ) ^ f := by
    have h1 : (1 : ℤ) ≤ (l : ℤ) ^ f := by
      calc (1 : ℤ) = 1 ^ f := by rw [one_pow]
        _ ≤ (l : ℤ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hl.pos) f
    have hl2 : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.two_le
    nlinarith [hl2, h1]
  have huv : (0 : ℤ) < (p : ℤ) ^ e * (l : ℤ) ^ f :=
    mul_pos (pow_pos hp0 e) (pow_pos hl0 f)
  have hF : (0 : ℤ) ≤ ((p : ℤ) - 1) * ((l : ℤ) - 1) := by
    have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl.two_le
    apply mul_nonneg <;> linarith
  have hRHS : (0 : ℤ) < 40 * (m : ℤ) * ((p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1)
      + (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) := by
    have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hterm : (0 : ℤ) < (p : ℤ) * (p : ℤ) ^ e + (l : ℤ) * (l : ℤ) ^ f - 1 := by linarith
    have h1 := mul_pos (mul_pos (by norm_num : (0 : ℤ) < 40) hmpos) hterm
    have h2 : (0 : ℤ) ≤ (r : ℤ) * (((p : ℤ) - 1) * ((l : ℤ) - 1)) :=
      mul_nonneg (by exact_mod_cast Nat.zero_le r) hF
    linarith
  have hA : (0 : ℤ) < ((p : ℤ) ^ e * (l : ℤ) ^ f)
      * ((m : ℤ) * (-14 * (p : ℤ) * (l : ℤ) + 54 * ((p : ℤ) + (l : ℤ) - 1))
        + 27 * (((p : ℤ) - 1) * ((l : ℤ) - 1))) := by
    rw [hid]; exact hRHS
  exact (mul_pos_iff_of_pos_left huv).mp hA

/-- Arithmetic classification for the `G > 0` case at `a = 3`:
`7pl < 27(p+l-1)` with primes `5 ≤ p < l` forces `(p,l) ∈ {(5,7),(5,11),(5,13)}`. -/
theorem a3_Gpos_pairs {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hp5 : 5 ≤ p) (hpl : p < l)
    (hlt : 7 * p * l < 27 * (p + l - 1)) :
    (p = 5 ∧ l = 7) ∨ (p = 5 ∧ l = 11) ∨ (p = 5 ∧ l = 13) := by
  have hpne6 : p ≠ 6 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 6) hp
  rcases eq_or_ne p 5 with rfl | hpne5
  · have hl13 : l < 14 := by omega
    have hl6 : 6 ≤ l := by omega
    interval_cases l
    · exact absurd hl (by decide)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hl (by decide)
    · exact absurd hl (by decide)
    · exact absurd hl (by decide)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd hl (by decide)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exfalso
    have hp7 : 7 ≤ p := by omega
    have hl11 : 11 ≤ l := by
      by_contra hc
      have hl8 : 8 ≤ l := by omega
      have hl10 : l ≤ 10 := by omega
      interval_cases l
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
    have hltz : (7 : ℤ) * (p : ℤ) * (l : ℤ) < 27 * ((p : ℤ) + (l : ℤ) - 1) := by
      have h1 : ((7 * p * l : ℕ) : ℤ) < ((27 * (p + l - 1) : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast [Nat.cast_sub (show (1 : ℕ) ≤ p + l by omega)] at h1
      linarith [h1]
    have hp7z : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
    have hl11z : (11 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl11
    have hprod : (0 : ℤ) ≤ ((p : ℤ) - 7) * ((l : ℤ) - 11) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hltz, hprod, hp7z, hl11z]

/-- Arithmetic classification from the `p ≥ 11`, `G < 0` inequality at `a = 3`:
`29pl < 189(p+l-1)` with primes `11 ≤ p < l` forces `(p,l) = (11,13)`. -/
theorem a3_large_pair_of_ineq {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hp11 : 11 ≤ p)
    (hpl : p < l) (hlt : 29 * p * l < 189 * (p + l - 1)) :
    p = 11 ∧ l = 13 := by
  have hpne12 : p ≠ 12 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 12) hp
  rcases eq_or_ne p 11 with rfl | hpne11
  · have hl14 : l < 15 := by omega
    have hl12 : 12 ≤ l := by omega
    interval_cases l
    · exact absurd hl (by decide)
    · exact ⟨rfl, rfl⟩
    · exact absurd hl (by decide)
  · exfalso
    have hp13 : 13 ≤ p := by omega
    have hl17 : 17 ≤ l := by
      by_contra hc
      have hl14 : 14 ≤ l := by omega
      have hl16 : l ≤ 16 := by omega
      interval_cases l
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
    have hltz : (29 : ℤ) * (p : ℤ) * (l : ℤ) < 189 * ((p : ℤ) + (l : ℤ) - 1) := by
      have h1 : ((29 * p * l : ℕ) : ℤ) < ((189 * (p + l - 1) : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast [Nat.cast_sub (show (1 : ℕ) ≤ p + l by omega)] at h1
      linarith [h1]
    have hp13z : (13 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp13
    have hl17z : (17 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl17
    have hprod : (0 : ℤ) ≤ ((p : ℤ) - 13) * ((l : ℤ) - 17) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hltz, hprod, hp13z, hl17z]

end Erdos470
