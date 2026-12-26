import Erdos470.Wiring
import Mathlib.Tactic

/-!
# Wave-12 W12-A: divisor-minimal powerful necessary conditions (scratch)

Imports `Erdos470.Wiring` (→ Discharge/Regime1Base: `ratio_le`,
`sigma_prime_pow_div_le`, `sigma_prime_pow_mul`; Sigma: `sigma_prime_pow_sum`,
`sigma_mul_of_coprime`, `coprime_of_prime_not_dvd`).

Content (new tail lemmas for the wave-11 divisor-minimal reduction,
Theorem R in `wave11_01_powerful.md`):

* `w12_f_lt_sup`: strict prime-power abundancy bound
  `σ(p^a)/p^a < p/(p-1)` (the integrated `sigma_prime_pow_div_le` is ≤;
  strictness is what makes the lower window strict).
* `w12_f_ge`: `σ(p^a)/p^a ≥ 1 + 1/p` for `a ≥ 1`.
* `w12_window` (M7, split form): if `N = M * p^α` (`p ∤ M` prime, `α ≥ 2`)
  is abundant and `M * p^(α-1)` is deficient, then
  `2(p-1)/p < I(M) < 2p/(p+1)`.  Applied with `M = N / p^(factorization)`,
  this is condition M7 of `wave12_01_powerful.md` — no Main Lemma needed.
* `w12_triple_lock`: the ω = 4 triple bound.  If odd primes `p<q<r` satisfy
  `sup(p)·sup(q)·sup(r) > 2(r+1)/(r+2)` (the consequence of M7 at the largest
  prime `a ≥ r+2`), then `(p,q,r) = (3,5,r≤29)` or `(3,7,r≤13)`.
  Mirrors `w7_lock` (Wiring) with the ω=3 lock replaced by this window.
-/

namespace Erdos470

open Finset

/-- Strict prime-power abundancy: `σ(p^a)/p^a < p/(p-1)`. -/
theorem w12_f_lt_sup {p a : ℕ} (hp : p.Prime) :
    (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) < (p : ℚ) / (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp1pos : 0 < (p : ℚ) - 1 := by linarith
  have hpa : (0 : ℚ) < (p : ℚ) ^ a := by positivity
  have key : (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) * ((p : ℚ) - 1) < (p : ℚ) := by
    rw [sigma_prime_pow_sum hp]
    push_cast
    rw [div_mul_eq_mul_div, sigma_prime_pow_mul p a]
    rw [div_lt_iff₀ hpa]
    have hpow : (p : ℚ) * (p : ℚ) ^ a = (p : ℚ) ^ (a + 1) := by rw [pow_succ']
    rw [hpow]
    linarith [pow_pos (by linarith : (0 : ℚ) < p) (a + 1)]
  exact (lt_div_iff₀ hp1pos).mpr key

/-- Lower prime-power abundancy: `σ(p^a)/p^a ≥ 1 + 1/p` for `a ≥ 1`
(only the top two terms of the geometric sum are used). -/
theorem w12_f_ge {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p : ℚ) + 1) / (p : ℚ) ≤ (sigma (p ^ a) : ℚ) / (p ^ a : ℚ) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hp0 : (0 : ℚ) < (p : ℚ) ^ (b + 1) :=
    pow_pos (by exact_mod_cast hp.pos) _
  have hle : (p : ℚ) ^ b + (p : ℚ) ^ (b + 1)
      ≤ ∑ i ∈ Finset.range (b + 2), (p : ℚ) ^ i := by
    have hsub : ({b, b + 1} : Finset ℕ) ⊆ Finset.range (b + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {b, b + 1})
      (t := Finset.range (b + 2)) (f := fun i => (p : ℚ) ^ i) hsub
      (fun i _ _ => pow_nonneg (by positivity) i)
    rwa [Finset.sum_pair (by omega : b ≠ b + 1)] at h
  have heq : ((p : ℚ) + 1) / (p : ℚ)
      = ((p : ℚ) ^ b + (p : ℚ) ^ (b + 1)) / (p : ℚ) ^ (b + 1) := by
    have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hpne2 : (p : ℚ) ^ (b + 1) ≠ 0 := pow_ne_zero _ hpne
    field_simp [hpne, hpne2]
    rw [pow_succ']
    ring
  rw [heq, sigma_prime_pow_sum hp]
  push_cast
  exact (div_le_div_iff₀ hp0 hp0).mpr (mul_le_mul_of_nonneg_right hle hp0.le)

/-- **M7 window (split form).**  `N = M * p^α` abundant, `M * p^(α-1)`
deficient, `p ∤ M` prime, `α ≥ 2` ⟹ `2(p-1)/p < I(M) < 2p/(p+1)`. -/
theorem w12_window {M p α : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hM : 0 < M)
    (hα : 2 ≤ α)
    (hab : 2 * (M * p ^ α) < sigma (M * p ^ α))
    (hdef : sigma (M * p ^ (α - 1)) < 2 * (M * p ^ (α - 1))) :
    (2 * ((p : ℚ) - 1)) / (p : ℚ) < (sigma M : ℚ) / (M : ℚ) ∧
      (sigma M : ℚ) / (M : ℚ) < (2 * (p : ℚ)) / ((p : ℚ) + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp1pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have h1 : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hpnen : (p : ℚ) ^ α ≠ 0 := by positivity
  have hcop : M.Coprime (p ^ α) :=
    (coprime_of_prime_not_dvd hp hpM).symm.pow_right α
  have hcop' : M.Coprime (p ^ (α - 1)) :=
    (coprime_of_prime_not_dvd hp hpM).symm.pow_right (α - 1)
  have hσN := sigma_mul_of_coprime hcop
  have hσD := sigma_mul_of_coprime hcop'
  have hIMpos : 0 < (sigma M : ℚ) / (M : ℚ) :=
    div_pos (by exact_mod_cast sigma_pos M (by omega)) (by exact_mod_cast hM)
  -- I(N) = I(M) * f_p(α) > 2
  have habQ : (2 : ℚ) < (sigma M : ℚ) / (M : ℚ)
      * ((sigma (p ^ α) : ℚ) / (p : ℚ) ^ α) := by
    have hposN : (0 : ℚ) < ((M * p ^ α : ℕ) : ℚ) := by positivity
    have h1 : (2 : ℚ) < (sigma (M * p ^ α) : ℚ) / ((M * p ^ α : ℕ) : ℚ) := by
      rw [lt_div_iff₀ hposN]
      exact_mod_cast hab
    rw [hσN] at h1
    push_cast at h1 ⊢
    rwa [← div_mul_div_comm] at h1
  -- I(M * p^(α-1)) = I(M) * f_p(α-1) < 2
  have hdefQ : (sigma M : ℚ) / (M : ℚ)
      * ((sigma (p ^ (α - 1)) : ℚ) / (p : ℚ) ^ (α - 1)) < 2 := by
    have hposN : (0 : ℚ) < ((M * p ^ (α - 1) : ℕ) : ℚ) := by positivity
    have h1 : (sigma (M * p ^ (α - 1)) : ℚ) / ((M * p ^ (α - 1) : ℕ) : ℚ) < 2 := by
      rw [div_lt_iff₀ hposN]
      exact_mod_cast hdef
    rw [hσD] at h1
    push_cast at h1 ⊢
    rwa [← div_mul_div_comm] at h1
  constructor
  · -- lower: 2 < I(M) * f(α) < I(M) * p/(p-1)
    have hf := w12_f_lt_sup hp (a := α)
    have hlt : (2 : ℚ) < (sigma M : ℚ) / (M : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) :=
      lt_of_lt_of_le habQ (mul_le_mul_of_nonneg_left hf.le hIMpos.le)
    rw [← mul_div_assoc] at hlt
    have hcross : 2 * ((p : ℚ) - 1) < (sigma M : ℚ) / (M : ℚ) * (p : ℚ) :=
      (lt_div_iff₀ hp1pos).mp hlt
    exact (div_lt_iff₀ hppos).mpr hcross
  · -- upper: I(M) * (1+1/p) ≤ I(M) * f(α-1) < 2
    have hf := w12_f_ge hp (show 1 ≤ α - 1 by omega)
    have hle : (sigma M : ℚ) / (M : ℚ) * (((p : ℚ) + 1) / (p : ℚ))
        ≤ (sigma M : ℚ) / (M : ℚ)
          * ((sigma (p ^ (α - 1)) : ℚ) / (p ^ (α - 1) : ℚ)) :=
      mul_le_mul_of_nonneg_left hf hIMpos.le
    have hlt : (sigma M : ℚ) / (M : ℚ) * (((p : ℚ) + 1) / (p : ℚ)) < 2 :=
      lt_of_le_of_lt hle hdefQ
    rw [← mul_div_assoc] at hlt
    have hcross : (sigma M : ℚ) / (M : ℚ) * ((p : ℚ) + 1) < 2 * (p : ℚ) :=
      (div_lt_iff₀ hppos).mp hlt
    exact (lt_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) + 1)).mpr hcross

/-- **ω = 4 triple lock.**  Odd primes `p < q < r` with
`sup(p)·sup(q)·sup(r) > 2(r+1)/(r+2)` satisfy `(p,q) = (3,5), r ≤ 29` or
`(p,q) = (3,7), r ≤ 13`.  (In the application, M7 at the fourth prime
`a ≥ r+2` gives exactly this hypothesis for `R = {p,q,r}`.) -/
theorem w12_triple_lock {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hp3 : 3 ≤ p)
    (h : (2 * ((r : ℚ) + 1)) / ((r : ℚ) + 2)
      < ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))
        * ((r : ℚ) / ((r : ℚ) - 1))) :
    (p = 3 ∧ q = 5 ∧ r ≤ 29) ∨ (p = 3 ∧ q = 7 ∧ r ≤ 13) := by
  -- product bound helper
  have hprod_le : ∀ {bu bv bw : ℚ}, (p : ℚ) / ((p : ℚ) - 1) ≤ bu →
      (q : ℚ) / ((q : ℚ) - 1) ≤ bv → (r : ℚ) / ((r : ℚ) - 1) ≤ bw →
      (0 : ℚ) ≤ bu → (0 : ℚ) ≤ bv →
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))
        * ((r : ℚ) / ((r : ℚ) - 1)) ≤ bu * bv * bw := by
    intro bu bv bw h1 h2 h3 hbu hbv
    have hnn : ∀ {x : ℕ}, x.Prime → (0 : ℚ) ≤ (x : ℚ) / ((x : ℚ) - 1) := by
      intro x hx
      have h2x : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx.two_le
      exact div_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul h1 h2 (hnn hq) hbu) h3
      (hnn hr) (mul_nonneg hbu hbv)
  have fbound : ∀ {x m : ℕ} {bx : ℚ}, 2 ≤ m → m ≤ x →
      (m : ℚ) / ((m : ℚ) - 1) ≤ bx → (x : ℚ) / ((x : ℚ) - 1) ≤ bx := by
    intro x m bx hm2 hmx hm
    exact le_trans (ratio_le hm2 hmx) hm
  -- RHS monotonicity: m ≤ r ⟹ 2(m+1)/(m+2) ≤ 2(r+1)/(r+2)
  have rhs_mono : ∀ {m : ℕ}, m ≤ r →
      (2 * ((m : ℚ) + 1)) / ((m : ℚ) + 2) ≤ (2 * ((r : ℚ) + 1)) / ((r : ℚ) + 2) := by
    intro m hmr
    have hm : (0 : ℚ) < (m : ℚ) + 2 := by positivity
    have hr' : (0 : ℚ) < (r : ℚ) + 2 := by positivity
    rw [div_le_div_iff₀ hm hr']
    have hmrq : (m : ℚ) ≤ (r : ℚ) := by exact_mod_cast hmr
    nlinarith
  by_cases hp5 : 5 ≤ p
  · exfalso
    have hq7 : 7 ≤ q := by
      have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
      omega
    have hr11 : 11 ≤ r := by
      have hne8 : r ≠ 8 := by rintro rfl; norm_num at hr
      have hne9 : r ≠ 9 := by rintro rfl; norm_num at hr
      have hne10 : r ≠ 10 := by rintro rfl; norm_num at hr
      omega
    have h1b : (p : ℚ) / ((p : ℚ) - 1) ≤ 5 / 4 :=
      fbound (by norm_num) hp5 (by norm_num)
    have h2b : (q : ℚ) / ((q : ℚ) - 1) ≤ 7 / 6 :=
      fbound (by norm_num) hq7 (by norm_num)
    have h3b : (r : ℚ) / ((r : ℚ) - 1) ≤ 11 / 10 :=
      fbound (by norm_num) hr11 (by norm_num)
    have hle := hprod_le h1b h2b h3b (by norm_num) (by norm_num)
    have hrhs : (24 / 13 : ℚ) ≤ (2 * ((r : ℚ) + 1)) / ((r : ℚ) + 2) := by
      have hh := rhs_mono (m := 11) hr11
      norm_num at hh
      exact hh
    have hcon : (24 / 13 : ℚ) < (5 / 4) * (7 / 6) * (11 / 10) :=
      lt_of_le_of_lt hrhs (lt_of_lt_of_le h hle)
    norm_num at hcon
  · have hp_eq : p = 3 := by
      have hne4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    subst hp_eq
    by_cases hq11 : 11 ≤ q
    · exfalso
      have hr13 : 13 ≤ r := by
        have hne12 : r ≠ 12 := by rintro rfl; norm_num at hr
        omega
      have h1 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) ≤ 3 / 2 := by norm_num
      have h2b : (q : ℚ) / ((q : ℚ) - 1) ≤ 11 / 10 :=
        fbound (by norm_num) hq11 (by norm_num)
      have h3b : (r : ℚ) / ((r : ℚ) - 1) ≤ 13 / 12 :=
        fbound (by norm_num) hr13 (by norm_num)
      have hle := hprod_le h1 h2b h3b (by norm_num) (by norm_num)
      have hrhs : (28 / 15 : ℚ) ≤ (2 * ((r : ℚ) + 1)) / ((r : ℚ) + 2) := by
        have hh := rhs_mono (m := 13) hr13
        norm_num at hh
        exact hh
      have hcon : (28 / 15 : ℚ) < (3 / 2) * (11 / 10) * (13 / 12) :=
        lt_of_le_of_lt hrhs (lt_of_lt_of_le h hle)
      norm_num at hcon
    · by_cases hq5 : q = 5
      · subst hq5
        refine Or.inl ⟨rfl, rfl, ?_⟩
        by_contra hgt
        have hr31 : 31 ≤ r := by
          have hne30 : r ≠ 30 := by rintro rfl; norm_num at hr
          omega
        have heq : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1)
            * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1))
            * ((r : ℚ) / ((r : ℚ) - 1))
            = (15 / 8 : ℚ) * ((r : ℚ) / ((r : ℚ) - 1)) := by
          have e3 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) = 3 / 2 := by norm_num
          have e5 : ((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) = 5 / 4 := by norm_num
          rw [e3, e5]
          ring
        rw [heq] at h
        have hr31q : (31 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr31
        have hpos1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
        have hpos2 : (0 : ℚ) < (r : ℚ) + 2 := by positivity
        have h' : (2 * ((r : ℚ) + 1)) / ((r : ℚ) + 2)
            < (15 * (r : ℚ)) / (8 * ((r : ℚ) - 1)) := by
          have e : (15 / 8 : ℚ) * ((r : ℚ) / ((r : ℚ) - 1))
              = (15 * (r : ℚ)) / (8 * ((r : ℚ) - 1)) := by
            rw [div_mul_div_comm]
          rwa [e] at h
        have hcross := (div_lt_div_iff₀ hpos2
          (by positivity : (0 : ℚ) < 8 * ((r : ℚ) - 1))).mp h'
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ (r : ℚ) - 31 by linarith)
          (show (0 : ℚ) ≤ (r : ℚ) + 1 by positivity)]
      · have hq7 : 7 ≤ q := by
          have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
          have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
          omega
        have hq_eq : q = 7 := by
          have hne8 : q ≠ 8 := by rintro rfl; norm_num at hq
          have hne9 : q ≠ 9 := by rintro rfl; norm_num at hq
          have hne10 : q ≠ 10 := by rintro rfl; norm_num at hq
          omega
        subst hq_eq
        refine Or.inr ⟨rfl, rfl, ?_⟩
        by_contra hgt
        have hr17 : 17 ≤ r := by
          have hne14 : r ≠ 14 := by rintro rfl; norm_num at hr
          have hne15 : r ≠ 15 := by rintro rfl; norm_num at hr
          have hne16 : r ≠ 16 := by rintro rfl; norm_num at hr
          omega
        have heq : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1)
            * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1))
            * ((r : ℚ) / ((r : ℚ) - 1))
            = (7 / 4 : ℚ) * ((r : ℚ) / ((r : ℚ) - 1)) := by
          have e3 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) = 3 / 2 := by norm_num
          have e7 : ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) = 7 / 6 := by norm_num
          rw [e3, e7]
          ring
        rw [heq] at h
        have hr17q : (17 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr17
        have hpos1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
        have hpos2 : (0 : ℚ) < (r : ℚ) + 2 := by positivity
        have h' : (2 * ((r : ℚ) + 1)) / ((r : ℚ) + 2)
            < (7 * (r : ℚ)) / (4 * ((r : ℚ) - 1)) := by
          have e : (7 / 4 : ℚ) * ((r : ℚ) / ((r : ℚ) - 1))
              = (7 * (r : ℚ)) / (4 * ((r : ℚ) - 1)) := by
            rw [div_mul_div_comm]
          rwa [e] at h
        have hcross := (div_lt_div_iff₀ hpos2
          (by positivity : (0 : ℚ) < 4 * ((r : ℚ) - 1))).mp h'
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ (r : ℚ) - 17 by linarith)
          (show (0 : ℚ) ≤ (r : ℚ) + 3 by positivity)]

end Erdos470
