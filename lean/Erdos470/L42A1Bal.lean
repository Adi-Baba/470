import Erdos470.StripBeta

/-!
Wave-4 W4-E scratch: (4,7,7) reduction for the a=1 q-prime cell, the
gcd(σ(n),n) ∣ 7 consequence, and the ω(n)=1 exclusion for
16σ(n) = 21n + 7; plus the analogous gcd consequences of β(n) ∈ {1,5}.
Imports the integrated `Erdos470.StripBeta` (hence Qprime/BetaA1/MasterEq).
No project files edited.
-/
namespace Erdos470

/-- **(4,7,7) master equation.** For `M = 3n`, `3 ∤ n`, a quasi-miss with
`m = 4`, `r = 7` satisfies `σ(3n) = 4σ(n)`, hence `16σ(n) = 21n + 7` in ℕ
(the `a₁ = 1` master equation `4mσ(n) = 3(2m−1)n + r` at `m = 4`, `r = 7`). -/
theorem a4477_master_eq {n : ℕ} (h : QuasiMiss (3 * n) 7 4) (hn : ¬ (3 ∣ n)) :
    16 * sigma n = 21 * n + 7 := by
  have h1 := a1_master h hn
  omega

/-- Any common divisor of `σ(n)` and `n` divides `7`, for a solution of
`16σ(n) = 21n + 7`: indeed it divides `16σ(n) − 21n = 7`. -/
theorem a4477_gcd_dvd_seven {n : ℕ} (hEq : 16 * sigma n = 21 * n + 7) :
    Nat.gcd (sigma n) n ∣ 7 := by
  have h1 : Nat.gcd (sigma n) n ∣ 16 * sigma n :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 16
  have h2 : Nat.gcd (sigma n) n ∣ 21 * n :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 21
  have h3 := Nat.dvd_sub h1 h2
  rwa [show 16 * sigma n - 21 * n = 7 by omega] at h3

/-- `7 ∣ σ(n)` for a solution of `16σ(n) = 21n + 7`
(since `7 ∣ 16σ(n)` and `7` is prime, `7 ∤ 16`). -/
theorem a4477_seven_dvd_sigma {n : ℕ} (hEq : 16 * sigma n = 21 * n + 7) :
    7 ∣ sigma n := by
  have h7 : (7 : ℕ) ∣ 16 * sigma n := by
    rw [hEq]
    exact ⟨3 * n + 1, by ring⟩
  rcases (by decide : Nat.Prime 7).dvd_mul.mp h7 with h | h
  · norm_num at h
  · exact h

/-- `n ≡ 5 (mod 16)` for a solution of `16σ(n) = 21n + 7`. -/
theorem a4477_n_mod16 {n : ℕ} (hEq : 16 * sigma n = 21 * n + 7) :
    n % 16 = 5 := by
  have hmod : (21 * n + 7) % 16 = 0 := by
    rw [← hEq]
    exact Nat.mul_mod_right 16 (sigma n)
  have hn16 : n % 16 < 16 := Nat.mod_lt n (by norm_num)
  omega

/-- With `β(n) = 3n − 2σ(n)`, a solution of `16σ(n) = 21n + 7` has
`8β(n) = 3n − 7` in ℤ (so `β(n) > 0` for `n ≥ 3`). -/
theorem a4477_eight_beta {n : ℕ} (hEq : 16 * sigma n = 21 * n + 7) :
    8 * beta n = 3 * (n : ℤ) - 7 := by
  have hEqZ : 16 * (sigma n : ℤ) = 21 * (n : ℤ) + 7 := by exact_mod_cast hEq
  unfold beta
  linarith

/-- **ω(n) = 1 exclusion for (4,7,7).** There is no prime power `n = p^e`
with `p` prime, `p ≠ 2, 3`, satisfying `16σ(n) = 21n + 7`.
Indeed `(p−1)σ(p^e) = p^{e+1} − 1` turns the equation into
`p^e(5p−21) + 7p + 9 = 0`, impossible for `p ≥ 5`. -/
theorem a4477_no_prime_pow {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hEq : 16 * sigma (p ^ e) = 21 * p ^ e + 7) : False := by
  rcases eq_or_ne e 0 with rfl | he
  · simp at hEq
  · have hp5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) hp
      have h2 := hp.two_le
      omega
    have hEqZ : 16 * (sigma (p ^ e) : ℤ) = 21 * (p : ℤ) ^ e + 7 := by
      have hcast : ((16 * sigma (p ^ e) : ℕ) : ℤ) = ((21 * p ^ e + 7 : ℕ) : ℤ) := by
        exact_mod_cast hEq
      push_cast at hcast
      exact hcast
    have hgeom := prime_pow_sigma_mul hp e
    have key : (p : ℤ) ^ e * (5 * (p : ℤ) - 21) + 7 * (p : ℤ) + 9 = 0 := by
      linear_combination -((p : ℤ) - 1) * hEqZ + 16 * hgeom
    have hp5Z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hnonneg : (0 : ℤ) ≤ (p : ℤ) ^ e * (5 * (p : ℤ) - 21) :=
      mul_nonneg (pow_nonneg (by linarith) e) (by linarith)
    linarith [key, hnonneg, hp5Z]

/-- `β(n) = 1` gives the ℕ equation `2σ(n) + 1 = 3n`. -/
theorem beta_one_eq {n : ℕ} (h : beta n = 1) : 2 * sigma n + 1 = 3 * n := by
  have hZ : (2 : ℤ) * (sigma n : ℤ) + 1 = 3 * (n : ℤ) := by
    unfold beta at h
    linarith
  have hcast : ((2 * sigma n + 1 : ℕ) : ℤ) = ((3 * n : ℕ) : ℤ) := by
    push_cast
    linarith [hZ]
  exact_mod_cast hcast

/-- `β(n) = 5` gives the ℕ equation `2σ(n) + 5 = 3n`. -/
theorem beta_five_eq {n : ℕ} (h : beta n = 5) : 2 * sigma n + 5 = 3 * n := by
  have hZ : (2 : ℤ) * (sigma n : ℤ) + 5 = 3 * (n : ℤ) := by
    unfold beta at h
    linarith
  have hcast : ((2 * sigma n + 5 : ℕ) : ℤ) = ((3 * n : ℕ) : ℤ) := by
    push_cast
    linarith [hZ]
  exact_mod_cast hcast

/-- `β(n) = 1` forces `gcd(σ(n), n) = 1` (any common divisor divides
`3n − 2σ(n) = 1`). -/
theorem beta_one_gcd_eq_one {n : ℕ} (h : beta n = 1) :
    Nat.gcd (sigma n) n = 1 := by
  have hEq := beta_one_eq h
  have h1 : Nat.gcd (sigma n) n ∣ 2 * sigma n :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
  have h2 : Nat.gcd (sigma n) n ∣ 3 * n :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
  have h3 := Nat.dvd_sub h2 h1
  rw [show 3 * n - 2 * sigma n = 1 by omega] at h3
  exact Nat.dvd_one.mp h3

/-- `β(n) = 5` forces `gcd(σ(n), n) ∣ 5`. -/
theorem beta_five_gcd_dvd_five {n : ℕ} (h : beta n = 5) :
    Nat.gcd (sigma n) n ∣ 5 := by
  have hEq := beta_five_eq h
  have h1 : Nat.gcd (sigma n) n ∣ 2 * sigma n :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
  have h2 : Nat.gcd (sigma n) n ∣ 3 * n :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
  have h3 := Nat.dvd_sub h2 h1
  rwa [show 3 * n - 2 * sigma n = 5 by omega] at h3

end Erdos470
