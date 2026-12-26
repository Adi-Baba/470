import Erdos470.QuasiMiss
import Erdos470.Parity
import Mathlib.Tactic.LinearCombination

namespace Erdos470

/-- `2σ(3^a) = 3^{a+1} - 1` in ℤ. -/
theorem sigma_three_pow_two_mul_int (a : ℕ) :
    2 * (sigma (3 ^ a) : ℤ) = (3 : ℤ) ^ (a + 1) - 1 := by
  rw [sigma_prime_pow_sum Nat.prime_three]
  have h := geom_sum_mul (3 : ℤ) (a + 1)
  push_cast
  linarith

/-- `2σ(3^a) = 3^{a+1} - 1` in ℕ. -/
theorem sigma_three_pow_two_mul_nat (a : ℕ) :
    2 * sigma (3 ^ a) = 3 ^ (a + 1) - 1 := by
  have h := sigma_three_pow_two_mul_int a
  have h1 : (1 : ℕ) ≤ 3 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hcast : ((3 ^ (a + 1) - 1 : ℕ) : ℤ) = (3 : ℤ) ^ (a + 1) - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have : ((2 * sigma (3 ^ a) : ℕ) : ℤ) = ((3 ^ (a + 1) - 1 : ℕ) : ℤ) := by
    rw [hcast]; push_cast; linarith [h]
  exact_mod_cast this

/-- General-`a` master eigen-equation (ℤ):
`m(3^{a+1}-1)(σ(n)-n) = ((m-2)3^a+m)·n + 2r`. -/
theorem master_general_int {a n r m : ℕ} (h : QuasiMiss (3 ^ a * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 0 < m) :
    (m : ℤ) * ((3 : ℤ) ^ (a + 1) - 1) * ((sigma n : ℤ) - (n : ℤ))
      = (((m : ℤ) - 2) * (3 : ℤ) ^ a + (m : ℤ)) * (n : ℤ) + 2 * (r : ℤ) := by
  obtain ⟨hMne, heq⟩ := h
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn)
  have hsig : sigma (3 ^ a * n) = sigma (3 ^ a) * sigma n := sigma_mul_of_coprime hcop
  rw [hsig] at heq
  have heqZ : (m : ℤ) * (sigma (3 ^ a) : ℤ) * (sigma n : ℤ)
      = (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ a * (n : ℤ)) + (r : ℤ) := by
    have hc : ((m * (sigma (3 ^ a) * sigma n) : ℕ) : ℤ)
        = (((2 * m - 1) * (3 ^ a * n) + r : ℕ) : ℤ) := by exact_mod_cast heq
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast at hc
    rw [hm2] at hc
    linarith [hc]
  have hS3 := sigma_three_pow_two_mul_int a
  have h3a : (3 : ℤ) ^ (a + 1) = 3 * (3 : ℤ) ^ a := by rw [pow_succ]; ring
  linear_combination 2 * heqZ - (m : ℤ) * (sigma n : ℤ) * hS3 - (m : ℤ) * (n : ℤ) * h3a

/-- `gcd(mσ(3^a), (2m-1)3^a) ∣ r` (ℕ), for `M = 3^a·n`, `3 ∤ n`. -/
theorem gcdAB_dvd_r {a n r m : ℕ} (h : QuasiMiss (3 ^ a * n) r m)
    (hn : ¬ (3 ∣ n)) :
    Nat.gcd (m * sigma (3 ^ a)) ((2 * m - 1) * 3 ^ a) ∣ r := by
  obtain ⟨hMne, heq⟩ := h
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn)
  have hsig : sigma (3 ^ a * n) = sigma (3 ^ a) * sigma n := sigma_mul_of_coprime hcop
  rw [hsig] at heq
  have hkey : (m * sigma (3 ^ a)) * sigma n = ((2 * m - 1) * 3 ^ a) * n + r := by
    have := heq
    ring_nf at this ⊢
    linarith [this]
  set d := Nat.gcd (m * sigma (3 ^ a)) ((2 * m - 1) * 3 ^ a) with hd
  have hd1 : d ∣ (m * sigma (3 ^ a)) * sigma n :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hd2 : d ∣ ((2 * m - 1) * 3 ^ a) * n :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hkey] at hd1
  have hsub := Nat.dvd_sub hd1 hd2
  simpa using hsub

/-- `mσ(3^a) ≤ (2m-1)3^a` for `m ≥ 2`. -/
theorem sigma_le_aux {a m : ℕ} (hm : 2 ≤ m) :
    m * sigma (3 ^ a) ≤ (2 * m - 1) * 3 ^ a := by
  have hS3 := sigma_three_pow_two_mul_int a
  have hcast : ((m * sigma (3 ^ a) : ℕ) : ℤ) ≤ (((2 * m - 1) * 3 ^ a : ℕ) : ℤ) := by
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast
    rw [hm2]
    have ht : (0 : ℤ) ≤ (3 : ℤ) ^ a := by positivity
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have h3a : (3 : ℤ) ^ (a + 1) = 3 * (3 : ℤ) ^ a := by rw [pow_succ]; ring
    rw [h3a] at hS3
    have hprod : (0 : ℤ) ≤ ((m : ℤ) - 2) * (3 : ℤ) ^ a :=
      mul_nonneg (by linarith) ht
    have h2 : 2 * ((m : ℤ) * (sigma (3 ^ a) : ℤ)) = (m : ℤ) * (3 * (3 : ℤ) ^ a - 1) := by
      rw [← hS3]; ring
    nlinarith [h2, hprod]
  exact_mod_cast hcast

/-- `gcd(C,K) = 2·gcd(A,B)` where `C=(m-2)3^a+m`, `K=m(3^{a+1}-1)`,
`A=mσ(3^a)`, `B=(2m-1)3^a`, for `m ≥ 2`. -/
theorem gcdCK_eq {a m : ℕ} (hm : 2 ≤ m) :
    Nat.gcd ((m - 2) * 3 ^ a + m) (m * (3 ^ (a + 1) - 1))
      = 2 * Nat.gcd (m * sigma (3 ^ a)) ((2 * m - 1) * 3 ^ a) := by
  have hA2 : m * (3 ^ (a + 1) - 1) = 2 * (m * sigma (3 ^ a)) := by
    rw [← sigma_three_pow_two_mul_nat a]; ring
  have hCle : m * sigma (3 ^ a) ≤ (2 * m - 1) * 3 ^ a := sigma_le_aux hm
  have hCeq : (m - 2) * 3 ^ a + m
      = 2 * ((2 * m - 1) * 3 ^ a - m * sigma (3 ^ a)) := by
    have hS3 := sigma_three_pow_two_mul_int a
    have hcast : (((m - 2) * 3 ^ a + m : ℕ) : ℤ)
        = ((2 * ((2 * m - 1) * 3 ^ a - m * sigma (3 ^ a)) : ℕ) : ℤ) := by
      have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
      have hm2' : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by
        rw [Nat.cast_sub hm]; push_cast; ring
      have h3a : (3 : ℤ) ^ (a + 1) = 3 * (3 : ℤ) ^ a := by rw [pow_succ]; ring
      have hRight : ((2 * ((2 * m - 1) * 3 ^ a - m * sigma (3 ^ a)) : ℕ) : ℤ)
          = 2 * (((2 * m - 1 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) ^ a
            - (m : ℤ) * (sigma (3 ^ a) : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hCle]; push_cast; ring
      rw [hRight]
      push_cast
      rw [Nat.cast_sub hm, hm2]
      push_cast
      rw [h3a] at hS3
      linear_combination (m : ℤ) * hS3
    exact_mod_cast hcast
  rw [hCeq, hA2, Nat.gcd_mul_left, Nat.gcd_sub_self_left hCle, Nat.gcd_comm]

/-- `gcd(C,K) ∣ 2r` (ℕ), general `a`, `m ≥ 2`. -/
theorem gcdCK_dvd_two_r {a n r m : ℕ} (h : QuasiMiss (3 ^ a * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 2 ≤ m) :
    Nat.gcd ((m - 2) * 3 ^ a + m) (m * (3 ^ (a + 1) - 1)) ∣ 2 * r := by
  rw [gcdCK_eq hm]
  exact mul_dvd_mul_left 2 (gcdAB_dvd_r h hn)

/-- RE form, step 1: `3 ∣ M`, `3 ∤ m`, `3 ∤ d(M)` (as `toNat`) force `3 ∤ r`. -/
theorem re_not_dvd_r {M r m : ℕ} (h : QuasiMiss M r m) (hm : 0 < m)
    (hdef : 0 ≤ deficiency M) (hM3 : (3 : ℕ) ∣ M)
    (h1 : ¬ ((3 : ℕ) ∣ m)) (h2 : ¬ ((3 : ℕ) ∣ Int.toNat (deficiency M))) :
    ¬ ((3 : ℕ) ∣ r) := by
  intro h3r
  have hkey := quasiMiss_deficiency h hm
  have hdvdZ : (3 : ℤ) ∣ (m : ℤ) * deficiency M := by
    rw [hkey]
    exact dvd_sub (by exact_mod_cast hM3) (by exact_mod_cast h3r)
  have hdefcast : ((Int.toNat (deficiency M) : ℕ) : ℤ) = deficiency M :=
    Int.toNat_of_nonneg hdef
  have hdvdZ' : (3 : ℤ) ∣ ((m * Int.toNat (deficiency M) : ℕ) : ℤ) := by
    push_cast
    rw [hdefcast]
    exact hdvdZ
  have hdvdN : (3 : ℕ) ∣ m * Int.toNat (deficiency M) :=
    Int.natCast_dvd_natCast.mp hdvdZ'
  rcases (Nat.prime_three.dvd_mul.mp hdvdN) with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- RE form, step 2: the RE hypotheses force `3 ∤ σ(n)` for `M = 3^a·n`, `a ≥ 1`. -/
theorem re_sigma_not_dvd {a n r m : ℕ} (ha : 1 ≤ a) (h : QuasiMiss (3 ^ a * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 0 < m) (hdef : 0 ≤ deficiency (3 ^ a * n))
    (h1 : ¬ ((3 : ℕ) ∣ m)) (h2 : ¬ ((3 : ℕ) ∣ Int.toNat (deficiency (3 ^ a * n)))) :
    ¬ ((3 : ℕ) ∣ sigma n) := by
  intro h3σ
  obtain ⟨hMne, heq⟩ := h
  have hcop : Nat.Coprime (3 ^ a) n :=
    Nat.Coprime.pow_left a (coprime_of_prime_not_dvd Nat.prime_three hn)
  have hsig : sigma (3 ^ a * n) = sigma (3 ^ a) * sigma n := sigma_mul_of_coprime hcop
  rw [hsig] at heq
  have heqZ : (m : ℤ) * (sigma (3 ^ a) : ℤ) * (sigma n : ℤ)
      = (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ a * (n : ℤ)) + (r : ℤ) := by
    have hc : ((m * (sigma (3 ^ a) * sigma n) : ℕ) : ℤ)
        = (((2 * m - 1) * (3 ^ a * n) + r : ℕ) : ℤ) := by exact_mod_cast heq
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast at hc
    rw [hm2] at hc
    linarith [hc]
  have h3σZ : (3 : ℤ) ∣ (sigma n : ℤ) := by exact_mod_cast h3σ
  have hLHS : (3 : ℤ) ∣ (m : ℤ) * (sigma (3 ^ a) : ℤ) * (sigma n : ℤ) :=
    dvd_mul_of_dvd_right h3σZ _
  rw [heqZ] at hLHS
  have ht3 : (3 : ℕ) ∣ 3 ^ a := dvd_pow_self 3 (by omega : a ≠ 0)
  have hterm : (3 : ℤ) ∣ (2 * (m : ℤ) - 1) * ((3 : ℤ) ^ a * (n : ℤ)) := by
    have ht3Z : (3 : ℤ) ∣ ((3 ^ a : ℕ) : ℤ) := by exact_mod_cast ht3
    push_cast at ht3Z
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht3Z _) _
  have h3rZ : (3 : ℤ) ∣ (r : ℤ) := by
    have hsub := dvd_sub hLHS hterm
    simpa using hsub
  have h3r : (3 : ℕ) ∣ r := by exact_mod_cast h3rZ
  have hM3 : (3 : ℕ) ∣ 3 ^ a * n := dvd_mul_of_dvd_left ht3 n
  exact re_not_dvd_r ⟨hMne, by rw [hsig]; exact heq⟩ hm hdef hM3 h1 h2 h3r

/-- RE form, step 3: a putative counterexample `r < 13` lies in `{1,5,7,11}`. -/
theorem re_small_cases {M r m : ℕ} (h : QuasiMiss M r m) (hm : 0 < m)
    (hM : Odd M) (hM3 : (3 : ℕ) ∣ M) (hdef : 0 ≤ deficiency M)
    (hde : Even (deficiency M))
    (h1 : ¬ ((3 : ℕ) ∣ m)) (h2 : ¬ ((3 : ℕ) ∣ Int.toNat (deficiency M)))
    (hr : r < 13) :
    r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
  have hodd : Odd r := residue_odd_of_even_deficiency h hm hM hdef hde
  have hnot3 : ¬ ((3 : ℕ) ∣ r) := re_not_dvd_r h hm hdef hM3 h1 h2
  obtain ⟨k, hk⟩ := hodd
  omega

/-- `gcd(σ(3^a), 2m-1) ∣ r` for any quasi-miss `M = 3^a·n` with `3 ∤ n`. -/
theorem gcd_sigma_three_dvd_r {a n r m : ℕ} (h : QuasiMiss (3 ^ a * n) r m)
    (hn : ¬ (3 ∣ n)) :
    Nat.gcd (sigma (3 ^ a)) (2 * m - 1) ∣ r := by
  have hdvd : Nat.gcd (sigma (3 ^ a)) (2 * m - 1) ∣ Nat.gcd (m * sigma (3 ^ a)) ((2 * m - 1) * 3 ^ a) := by
    rw [Nat.dvd_gcd_iff]
    constructor
    · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  exact dvd_trans hdvd (gcdAB_dvd_r h hn)

/-- `a₁ = 1` RE form: `3 ∤ β` where `β = 3n - 2σ(n)`. -/
theorem a1_re_beta_not_dvd {n r m : ℕ} (h : QuasiMiss (3 * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 0 < m) (hdef : 0 ≤ deficiency (3 * n))
    (h1 : ¬ ((3 : ℕ) ∣ m)) (h2 : ¬ ((3 : ℕ) ∣ Int.toNat (deficiency (3 * n)))) :
    ¬ ((3 : ℤ) ∣ beta n) := by
  have hσ := re_sigma_not_dvd (a := 1) (by norm_num) (by simpa using h) hn hm
    (by simpa using hdef) h1 (by simpa using h2)
  intro h3β
  apply hσ
  have h3σZ : (3 : ℤ) ∣ (sigma n : ℤ) := by
    unfold beta at h3β
    omega
  exact_mod_cast h3σZ

end Erdos470
