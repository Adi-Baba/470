import Erdos470.PrimDiv
import Erdos470.BhvLoc
import Erdos470.L42Bal2

/-!
Wave-7 W7-E scratch: PrimDiv forcing for the (4,7,7) equation
`16σ(n) = 21n + 7` and the a=1 β-location form.

Contents (all proved, no sorry):
* `two_pow_add_one_dvd_sigma`: for `α+1 = 2^k`, `Φ_{2^k}(p) = p^{2^{k-1}}+1 ∣ σ(p^α)`
  (grouping the geometric sum in two halves).
* `exists_prime_modEq_one_dvd_sigma_two_pow`: for odd prime `p` and `k ≥ 2`,
  `σ(p^α)` (`α+1 = 2^k`) has a prime divisor `s ≡ 1 [MOD 2^k]`
  (odd prime divisor of `p^{2^{k-1}}+1`, which is `≡ 2 [MOD 4]`; order argument).
  Together with integrated `PrimDiv.exists_prime_modEq_one_dvd_sigma_of_odd`
  this covers **every** exponent `α ≥ 2`: either `α+1` has an odd prime
  divisor, or `α+1 = 2^k` with `k ≥ 2`.
* (4,7,7) forcing: such a prime `s ∣ σ(p^α) ∣ 21C + 7p`, and `s ∣ n → s = 7`
  (cross-prime, integrated `a4477_prime_dvd_imp_eq_seven`); for `ℓ ≥ 5`,
  `s ∣ 3C + p`; size bounds `Φ_ℓ(p) ≤ 21C + 7p`, `p^{ℓ-1} ≤ 21C + 7p`,
  and `p^{2^{k-1}}+1 ≤ 21C + 7p` in the 2-power case.
* Squarefree restriction: exponent `1` with `p ≡ 2 [MOD 3]` is impossible.
* a=1 location form for the β case: `σ(p^α) ∣ 3(2m-1)C + rp`.
-/
namespace Erdos470

/-- Odd squares are `1 [MOD 4]`. -/
theorem odd_sq_mod_four {x : ℕ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  have h1 : x % 2 = 1 := Nat.odd_iff.mp hx
  have hlt : x % 4 < 4 := Nat.mod_lt x (by norm_num)
  have hcases : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases hcases with h | h <;> rw [h] <;> norm_num

/-- `p^m ≡ 1 [MOD 4]` for odd `p` and even `m`. -/
theorem odd_pow_mod_four {p m : ℕ} (hp : Odd p) (hm : Even m) : p ^ m % 4 = 1 := by
  obtain ⟨t, ht⟩ := hm
  have hodd : Odd (p ^ t) := hp.pow
  have hsq : (p ^ t) ^ 2 % 4 = 1 := odd_sq_mod_four hodd
  have heq : p ^ m = (p ^ t) ^ 2 := by rw [ht, pow_add]; ring
  rw [heq]; exact hsq

/-- **2-power cyclotomic divisor.** If `α + 1 = 2^k` and `m = 2^{k-1}`, then
`p^m + 1 = Φ_{2^k}(p)` divides `σ(p^α)`: group the geometric sum
`∑_{i<2m} p^i = ∑_{i<m} p^i + p^m ∑_{i<m} p^i`. -/
theorem two_pow_add_one_dvd_sigma {p α k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hα : α + 1 = 2 ^ k) :
    (p ^ (2 ^ (k - 1)) + 1) ∣ sigma (p ^ α) := by
  set m := 2 ^ (k - 1) with hm_def
  have hmk : 2 ^ k = m + m := by
    have hk1 : (k - 1) + 1 = k := by omega
    have h1 : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [← hk1]
      rw [pow_succ]
    rw [h1, hm_def]; ring
  have hsum : sigma (p ^ α) = ∑ i ∈ Finset.range (m + m), p ^ i := by
    rw [sigma_prime_pow_sum hp, hα, hmk]
  refine ⟨∑ i ∈ Finset.range m, p ^ i, ?_⟩
  rw [hsum, Finset.sum_range_add]
  have hshift : ∀ i ∈ Finset.range m, p ^ (m + i) = p ^ m * p ^ i := by
    intro i _; rw [pow_add]
  rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum]
  ring

/-- **2-power primitive divisor.** For an odd prime `p`, `k ≥ 2`, and
`α + 1 = 2^k`, the number `σ(p^α)` has a prime divisor `s ≡ 1 [MOD 2^k]`.
Proof: `p^{2^{k-1}}+1 ≡ 2 [MOD 4]` has an odd prime divisor `s`; then
`p^{2^{k-1}} ≡ -1 [MOD s]` has order exactly `2^k`, so `2^k ∣ s - 1`. -/
theorem exists_prime_modEq_one_dvd_sigma_two_pow {p α k : ℕ} (hp : p.Prime)
    (hpodd : Odd p) (hk : 2 ≤ k) (hα : α + 1 = 2 ^ k) :
    ∃ s : ℕ, s.Prime ∧ s ∣ sigma (p ^ α) ∧ s ≡ 1 [MOD 2 ^ k] := by
  set m := 2 ^ (k - 1) with hm_def
  have hmpos : 0 < m := by rw [hm_def]; positivity
  have hm2 : 2 ≤ m := by
    rw [hm_def]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmeven : Even m := by
    obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 1 := ⟨k - 2, by omega⟩
    refine ⟨2 ^ t, ?_⟩
    rw [hm_def, ht, pow_succ]; ring
  have hmk : 2 ^ k = m + m := by
    have hk1 : (k - 1) + 1 = k := by omega
    have h1 : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [← hk1]
      rw [pow_succ]
    rw [h1, hm_def]; ring
  have hdvdPhi : (p ^ m + 1) ∣ sigma (p ^ α) := by
    have h := two_pow_add_one_dvd_sigma hp hk hα
    rw [← hm_def] at h
    exact h
  -- odd prime divisor of p^m + 1
  have hpmod : p ^ m % 4 = 1 := odd_pow_mod_four hpodd hmeven
  have hmod4 : (p ^ m + 1) % 4 = 2 := by
    rw [Nat.add_mod, hpmod]
  have hp3 : 3 ≤ p := by
    obtain ⟨a, ha⟩ := hpodd
    have h2 := hp.two_le
    omega
  have hpm9 : 9 ≤ p ^ m := by
    calc (9 : ℕ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      _ ≤ p ^ m := Nat.pow_le_pow_left hp3 m
  have hhalfodd : Odd ((p ^ m + 1) / 2) := by
    rw [Nat.odd_iff]
    omega
  have hhalfgt : 1 < (p ^ m + 1) / 2 := by omega
  obtain ⟨s, hsprime, hsdivhalf⟩ :=
    Nat.exists_prime_and_dvd (show (p ^ m + 1) / 2 ≠ 1 by omega)
  have hsdiv : s ∣ p ^ m + 1 := by
    refine dvd_trans hsdivhalf ⟨2, by omega⟩
  have hsodd : Odd s := by
    apply hsprime.odd_of_ne_two
    intro hs2
    rw [hs2] at hsdivhalf
    obtain ⟨t, ht⟩ := hsdivhalf
    obtain ⟨u, hu⟩ := hhalfodd
    omega
  haveI : Fact s.Prime := ⟨hsprime⟩
  have hs0 : (p : ZMod s) ≠ 0 := by
    intro hz
    have hsp : s ∣ p := (ZMod.natCast_eq_zero_iff p s).mp hz
    have hspm : s ∣ p ^ m :=
      dvd_trans hsp (dvd_pow_self p (by omega : m ≠ 0))
    have h1 : s ∣ 1 := by
      have hsub := Nat.dvd_sub hsdiv hspm
      simpa using hsub
    have hle : s ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have h2 := hsprime.two_le
    omega
  have hpowm : (p : ZMod s) ^ m = -1 := by
    have hz0 : ((p ^ m + 1 : ℕ) : ZMod s) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hsdiv
    push_cast at hz0
    have h := eq_neg_of_add_eq_zero_left hz0
    simpa using h
  have hpow2k : (p : ZMod s) ^ (2 ^ k) = 1 := by
    rw [hmk, pow_add, hpowm]
    norm_num
  have hord_dvd : orderOf (p : ZMod s) ∣ 2 ^ k :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow2k
  have hord_not : ¬ orderOf (p : ZMod s) ∣ m := by
    intro hd
    have h1 : (p : ZMod s) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hpowm] at h1
    have h2 : (2 : ZMod s) = 0 := by linear_combination -h1
    have hs2dvd : s ∣ 2 := by
      have h2' : ((2 : ℕ) : ZMod s) = 0 := by exact_mod_cast h2
      exact (ZMod.natCast_eq_zero_iff 2 s).mp h2'
    have hs2 : s = 2 := (Nat.prime_dvd_prime_iff_eq hsprime Nat.prime_two).mp hs2dvd
    obtain ⟨u, hu⟩ := hsodd
    omega
  have hord_eq : orderOf (p : ZMod s) = 2 ^ k := by
    obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have hjk_eq : j = k := by
      by_contra hne
      have hlt : j < k := by omega
      have hdvd_m : orderOf (p : ZMod s) ∣ m := by
        rw [hj, hm_def]
        exact pow_dvd_pow 2 (by omega)
      exact hord_not hdvd_m
    rw [hj, hjk_eq]
  have hdvdsm1 : 2 ^ k ∣ s - 1 := by
    have h2 := ZMod.orderOf_dvd_card_sub_one (p := s) (a := (p : ZMod s)) hs0
    rwa [hord_eq] at h2
  exact ⟨s, hsprime, dvd_trans hsdiv hdvdPhi,
    modEq_one_of_dvd_sub_one hsprime.one_le hdvdsm1⟩

/-- (4,7,7) location divisibility for a prime divisor `s` of `σ(p^α)`:
any such prime divides `21C + 7p` and divides `σ(n)`. -/
theorem a4477_prime_dvd_location {n p α C s : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 16 * sigma n = 21 * n + 7) (hs : s.Prime) (hsdvd : s ∣ sigma (p ^ α)) :
    s ∣ 21 * C + 7 * p ∧ s ∣ sigma n ∧ (s ∣ n → s = 7) := by
  have hloc : sigma (p ^ α) ∣ 21 * C + 7 * p :=
    sigma_prime_pow_dvd_linear_4477 hp hcop hn hEq
  have hsign : sigma (p ^ α) ∣ sigma n :=
    sigma_prime_pow_dvd_sigma_of_mul hcop hn
  refine ⟨dvd_trans hsdvd hloc, dvd_trans hsdvd hsign, ?_⟩
  intro hsn
  exact a4477_prime_dvd_imp_eq_seven hs hEq hsn (dvd_trans hsdvd hsign)

/-- **(4,7,7) PrimDiv forcing, odd prime index.** If odd prime `ℓ ∣ α+1`
for an exact prime-power factor `p^α ‖ n` of a solution, then `σ(p^α)`
(and `σ(n)`) has a prime divisor `s ≡ 1 [MOD ℓ]` with `s ∣ 21C + 7p`;
moreover `s ∣ n` would force `s = 7`. -/
theorem a4477_forcing_of_odd_prime_dvd {n p α C ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdvd : ℓ ∣ α + 1)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 16 * sigma n = 21 * n + 7) :
    ∃ s : ℕ, s.Prime ∧ s ∣ sigma (p ^ α) ∧ s ≡ 1 [MOD ℓ] ∧
      s ∣ 21 * C + 7 * p ∧ (s ∣ n → s = 7) := by
  obtain ⟨s, hs, hsdvd, hsmod⟩ :=
    exists_prime_modEq_one_dvd_sigma_of_odd hp hℓ hℓ2 hdvd
  obtain ⟨hloc, -, hcross⟩ := a4477_prime_dvd_location hp hcop hn hEq hs hsdvd
  exact ⟨s, hs, hsdvd, hsmod, hloc, hcross⟩

/-- **(4,7,7) PrimDiv forcing, refined for `ℓ ≥ 5`.** Then the primitive
prime is `≠ 7`, hence `s ∣ 3C + p` and `s ≤ 3C + p`. -/
theorem a4477_forcing_of_prime_dvd_ge_five {n p α C ℓ s : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hdvd : ℓ ∣ α + 1)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 16 * sigma n = 21 * n + 7) (hs : s.Prime)
    (hsdvd : s ∣ sigma (p ^ α)) (hsmod : s ≡ 1 [MOD ℓ]) :
    s ∣ 3 * C + p ∧ s ≤ 3 * C + p := by
  obtain ⟨hloc, -, -⟩ := a4477_prime_dvd_location hp hcop hn hEq hs hsdvd
  have hsne7 : s ≠ 7 := by
    intro h7
    subst h7
    have hdvd6 : ℓ ∣ 6 := by
      have h := (Nat.modEq_iff_dvd' (show 1 ≤ 7 by norm_num)).mp hsmod.symm
      simpa using h
    have hle : ℓ ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
    interval_cases ℓ
    · exact absurd hdvd6 (by norm_num)
    · exact absurd hℓ (by decide)
  have heq : 21 * C + 7 * p = 7 * (3 * C + p) := by ring
  rw [heq] at hloc
  rcases (hs.dvd_mul.mp hloc) with h7 | h3
  · have hs7 : s = 7 := (Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h7
    exact absurd hs7 hsne7
  · exact ⟨h3, Nat.le_of_dvd (by have := hp.pos; omega) h3⟩

/-- **Size bound from PrimDiv + location (odd index).** `Φ_ℓ(p) ∣ σ(p^α) ∣ 21C+7p`,
hence `Φ_ℓ(p) ≤ 21C + 7p` and `p^{ℓ-1} ≤ 21C + 7p`. -/
theorem a4477_phi_le {n p α C ℓ : ℕ} (hp : p.Prime) (hℓ : 2 ≤ ℓ)
    (hdvd : ℓ ∣ α + 1) (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 16 * sigma n = 21 * n + 7) :
    Phi p ℓ ≤ 21 * C + 7 * p ∧ p ^ (ℓ - 1) ≤ 21 * C + 7 * p := by
  have hloc : sigma (p ^ α) ∣ 21 * C + 7 * p :=
    sigma_prime_pow_dvd_linear_4477 hp hcop hn hEq
  have hPhi : Phi p ℓ ∣ 21 * C + 7 * p :=
    dvd_trans (phi_dvd_sigma hp hdvd) hloc
  have hpos : 0 < 21 * C + 7 * p := by have := hp.pos; omega
  have hle : Phi p ℓ ≤ 21 * C + 7 * p := Nat.le_of_dvd hpos hPhi
  refine ⟨hle, le_trans ?_ hle⟩
  have hmem : ℓ - 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum (f := fun i : ℕ => p ^ i)
    (fun i _ => Nat.zero_le (p ^ i)) hmem
  exact hsingle

/-- **(4,7,7) PrimDiv forcing, 2-power index.** If `α + 1 = 2^k`, `k ≥ 2`,
`p` odd, then `σ(p^α)` has a prime divisor `s ≡ 1 [MOD 2^k]` with
`s ∣ 21C + 7p` (hence `s ∣ 3C + p`, as `s ≠ 7`), and the size bound
`p^{2^{k-1}} + 1 ≤ 21C + 7p` holds. -/
theorem a4477_forcing_of_two_pow {n p α C k : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hk : 2 ≤ k) (hα : α + 1 = 2 ^ k)
    (hcop : Nat.Coprime (p ^ α) C) (hn : n = p ^ α * C)
    (hEq : 16 * sigma n = 21 * n + 7) :
    (∃ s : ℕ, s.Prime ∧ s ∣ sigma (p ^ α) ∧ s ≡ 1 [MOD 2 ^ k] ∧
      s ∣ 3 * C + p ∧ (s ∣ n → s = 7)) ∧ p ^ (2 ^ (k - 1)) + 1 ≤ 21 * C + 7 * p := by
  obtain ⟨s, hs, hsdvd, hsmod⟩ :=
    exists_prime_modEq_one_dvd_sigma_two_pow hp hpodd hk hα
  obtain ⟨hloc, -, hcross⟩ := a4477_prime_dvd_location hp hcop hn hEq hs hsdvd
  have hsne7 : s ≠ 7 := by
    intro h7
    subst h7
    rcases (show k = 2 ∨ 3 ≤ k by omega) with hk2 | hk3
    · rw [hk2] at hsmod
      exact absurd hsmod (by decide)
    · have h8 : 8 ≤ 2 ^ k := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      have h7lt : (7 : ℕ) % (2 ^ k) = 7 := Nat.mod_eq_of_lt (by omega)
      have h1lt : (1 : ℕ) % (2 ^ k) = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.ModEq, h7lt, h1lt] at hsmod
      norm_num at hsmod
  have heq : 21 * C + 7 * p = 7 * (3 * C + p) := by ring
  have h3dvd : s ∣ 3 * C + p := by
    rw [heq] at hloc
    rcases (hs.dvd_mul.mp hloc) with h7 | h3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h7) hsne7
    · exact h3
  refine ⟨⟨s, hs, hsdvd, hsmod, h3dvd, hcross⟩, ?_⟩
  have hdvdPhi : (p ^ (2 ^ (k - 1)) + 1) ∣ sigma (p ^ α) :=
    two_pow_add_one_dvd_sigma hp hk hα
  have hloc2 : sigma (p ^ α) ∣ 21 * C + 7 * p :=
    sigma_prime_pow_dvd_linear_4477 hp hcop hn hEq
  have hpos : 0 < 21 * C + 7 * p := by have := hp.pos; omega
  exact Nat.le_of_dvd hpos (dvd_trans hdvdPhi hloc2)

/-- **Squarefree restriction.** In a (4,7,7) solution, an exact exponent-1
prime `p ≡ 2 [MOD 3]` is impossible (RE forces even exponent there). -/
theorem a4477_no_exponent_one_of_mod_three_two {n p C : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 2) (hcop : Nat.Coprime p C) (hn : n = p * C)
    (hEq : 16 * sigma n = 21 * n + 7) : False := by
  have hn' : n = p ^ 1 * C := by simpa using hn
  have hcop' : Nat.Coprime (p ^ 1) C := by simpa using hcop
  have heven := a4477_exponent_even_of_coprime hp hp3 hn' hcop' hEq
  obtain ⟨r, hr⟩ := heven
  omega

/-- **Concrete cross-prime exclusion.** If `5^2 ‖ n` in a (4,7,7) solution,
then `31 = Φ₃(5) ∣ σ(n)`, so by cross-divisibility `31 ∤ n` (else `31 = 7`). -/
theorem a4477_not_dvd_of_five_sq {n C : ℕ}
    (hcop : Nat.Coprime (5 ^ 2) C) (hn : n = 5 ^ 2 * C)
    (hEq : 16 * sigma n = 21 * n + 7) : ¬ (31 ∣ n) := by
  intro h31
  have h1 : (31 : ℕ) ∣ sigma (5 ^ 2) := by
    rw [show ((5 : ℕ) ^ 2) = 25 by norm_num, sigma_25_eq]
  have hsign : (31 : ℕ) ∣ sigma n :=
    dvd_trans h1 (sigma_prime_pow_dvd_sigma_of_mul hcop hn)
  have h317 := a4477_prime_dvd_imp_eq_seven (by decide) hEq h31 hsign
  norm_num at h317

/-- **a=1 location form (β case).** For `QuasiMiss (3n) r m` and an exact
split `n = p^α * C`, `σ(p^α) ∣ 3(2m-1)C + rp`. -/
theorem a1_sigma_prime_pow_dvd_linear {n r m p α C : ℕ}
    (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n)) (hp : p.Prime)
    (hcop : Nat.Coprime (p ^ α) C) (hneq : n = p ^ α * C) :
    sigma (p ^ α) ∣ 3 * (2 * m - 1) * C + r * p := by
  have hsign : sigma (p ^ α) ∣ sigma n :=
    sigma_prime_pow_dvd_sigma_of_mul hcop hneq
  have hmaster := a1_master h hn
  have hdvd : sigma (p ^ α) ∣ 3 * (2 * m - 1) * n + r := by
    have h1 : sigma (p ^ α) ∣ 4 * m * sigma n :=
      dvd_mul_of_dvd_right hsign _
    rwa [hmaster] at h1
  exact sigma_prime_pow_dvd_linear hp hneq hdvd

/-- **a=1 PrimDiv forcing (odd index, β case).** The primitive prime for
`p^α` divides the β-location form `3(2m-1)C + rp`. -/
theorem a1_forcing_of_odd_prime_dvd {n r m p α C ℓ : ℕ}
    (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n)) (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdvd : ℓ ∣ α + 1)
    (hcop : Nat.Coprime (p ^ α) C) (hneq : n = p ^ α * C) :
    ∃ s : ℕ, s.Prime ∧ s ∣ sigma (p ^ α) ∧ s ≡ 1 [MOD ℓ] ∧
      s ∣ 3 * (2 * m - 1) * C + r * p := by
  obtain ⟨s, hs, hsdvd, hsmod⟩ :=
    exists_prime_modEq_one_dvd_sigma_of_odd hp hℓ hℓ2 hdvd
  exact ⟨s, hs, hsdvd, hsmod,
    dvd_trans hsdvd (a1_sigma_prime_pow_dvd_linear h hn hp hcop hneq)⟩

end Erdos470
