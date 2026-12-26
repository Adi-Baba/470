import Erdos470.Final
import Erdos470.Slack
import Mathlib.Tactic

/-!
# Wave-12 W12-C (pairing route): powerful ω=3 families — `w8FamCond` components

Scratch only; namespace `Erdos470`, names `w1203*`. Companion:
`wave12_03_pairing.md` (proof; §4.2 finite+BIG profile verification in
`wave12_03_famslack2.py`). NOTE: sibling session concurrently writes
`wave12_03_famslack.lean` (bracket route); this file is the independent
pairing-route counterpart, kept under a distinct name to avoid collision.

Proved: factor monotonicity `w1203_f_mono`, `I`/`sigma` factorisation,
minimal-tuple dominance `w1203_mu_dominates` ((2,2,2)@7, (3,2,2)@11,
(3,3,2)@13, (4,2,2)@13), full excess conjunct `w1203_excess_ge`
(`24+2N≤σ(N)` via `E(N)≥E(μ)≥921`), full `D≤276` slack branch
`w1203_slack71_of_le_276` (Cap276 at q=277), and the `D>276` reduction
`w1203_slack71_of_I_T` (pairing `mul_recip_sum_eq` + `Psi_mono_of_dvd`).
-/

namespace Erdos470

open Finset

/-- Closed form `σ(p^k)/p^k = (p − (p^k)⁻¹)/(p−1)` over `ℚ`. -/
theorem w1203_sigma_prime_pow_div_eq {p k : ℕ} (hp : p.Prime) :
    (sigma (p ^ k) : ℚ) / ((p : ℚ) ^ k)
      = ((p : ℚ) - (((p : ℚ) ^ k))⁻¹) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp0 : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have hpm1 : ((p : ℚ) - 1) ≠ 0 := by linarith
  have hgeom : (∑ i ∈ Finset.range (k + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1)
      = (p : ℚ) ^ (k + 1) - 1 := geom_sum_mul (p : ℚ) (k + 1)
  have hcast : ((sigma (p ^ k) : ℕ) : ℚ)
      = ∑ i ∈ Finset.range (k + 1), (p : ℚ) ^ i := by
    rw [sigma_prime_pow_sum hp, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [hcast]
  have hS : (∑ i ∈ Finset.range (k + 1), (p : ℚ) ^ i)
      = ((p : ℚ) ^ (k + 1) - 1) / ((p : ℚ) - 1) := by
    rw [eq_div_iff hpm1]
    exact hgeom
  rw [hS, pow_succ]; field_simp

/-- The abundancy factor `σ(p^k)/p^k` is monotone in `k`. -/
theorem w1203_f_mono {p b a : ℕ} (hp : p.Prime) (h : b ≤ a) :
    (sigma (p ^ b) : ℚ) / ((p : ℚ) ^ b) ≤ (sigma (p ^ a) : ℚ) / ((p : ℚ) ^ a) := by
  rw [w1203_sigma_prime_pow_div_eq hp, w1203_sigma_prime_pow_div_eq hp]
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hpow : (p : ℚ) ^ b ≤ (p : ℚ) ^ a :=
    pow_le_pow_right₀ (by linarith) h
  have hinv : (((p : ℚ) ^ a))⁻¹ ≤ (((p : ℚ) ^ b))⁻¹ :=
    inv_anti₀ (by positivity) hpow
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  exact (div_le_div_iff_of_pos_right hp1).mpr (by linarith)

/-- `I` factorises over the three prime-power parts. -/
theorem w1203_I_factor {r a b c : ℕ} (hr : r.Prime) (h5r : 5 < r) :
    I (3 ^ a * 5 ^ b * r ^ c)
      = ((sigma (3 ^ a) : ℚ) / ((3 : ℚ) ^ a))
        * ((sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b))
        * ((sigma (r ^ c) : ℚ) / ((r : ℚ) ^ c)) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h13 : (3 : ℕ) < r := by omega
  have h35 : (3 : ℕ) < 5 := by norm_num
  have hcop1 : (3 ^ a).Coprime (5 ^ b) :=
    Nat.Coprime.pow a b (prime_cop_of_lt h3 h5 h35)
  have hcop2 : (3 ^ a * 5 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c (prime_cop_of_lt h3 hr h13),
      Nat.Coprime.pow b c (prime_cop_of_lt h5 hr h5r)⟩
  unfold I
  rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]
  push_cast
  have h1 : ((3 : ℚ)) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have h2 : ((5 : ℚ)) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  have h3' : ((r : ℚ)) ^ c ≠ 0 := pow_ne_zero c (by exact_mod_cast hr.ne_zero)
  field_simp

/-- `sigma` factorises over the three prime-power parts (ℕ form). -/
theorem w1203_sigma_factor {r a b c : ℕ} (hr : r.Prime) (h5r : 5 < r) :
    sigma (3 ^ a * 5 ^ b * r ^ c)
      = sigma (3 ^ a) * sigma (5 ^ b) * sigma (r ^ c) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h13 : (3 : ℕ) < r := by omega
  have h35 : (3 : ℕ) < 5 := by norm_num
  have hcop1 : (3 ^ a).Coprime (5 ^ b) :=
    Nat.Coprime.pow a b (prime_cop_of_lt h3 h5 h35)
  have hcop2 : (3 ^ a * 5 ^ b).Coprime (r ^ c) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow a c (prime_cop_of_lt h3 hr h13),
      Nat.Coprime.pow b c (prime_cop_of_lt h5 hr h5r)⟩
  rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1]

theorem w1203_f3_2 : (sigma (3 ^ 2) : ℚ) / ((3 : ℚ) ^ 2) = 13 / 9 := by
  rw [sigma_prime_pow_sum (show Nat.Prime 3 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_f3_3 : (sigma (3 ^ 3) : ℚ) / ((3 : ℚ) ^ 3) = 40 / 27 := by
  rw [sigma_prime_pow_sum (show Nat.Prime 3 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_f5_2 : (sigma (5 ^ 2) : ℚ) / ((5 : ℚ) ^ 2) = 31 / 25 := by
  rw [sigma_prime_pow_sum (show Nat.Prime 5 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_f7_2 : (sigma (7 ^ 2) : ℚ) / (((7 : ℕ) : ℚ) ^ 2) = 57 / 49 := by
  rw [sigma_prime_pow_sum (show Nat.Prime 7 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_f11_2 : (sigma (11 ^ 2) : ℚ) / (((11 : ℕ) : ℚ) ^ 2) = 133 / 121 := by
  rw [sigma_prime_pow_sum (show Nat.Prime 11 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_f13_2 : (sigma (13 ^ 2) : ℚ) / (((13 : ℕ) : ℚ) ^ 2) = 183 / 169 := by
  rw [sigma_prime_pow_sum (show Nat.Prime 13 by norm_num)]
  norm_num [Finset.sum_range_succ]

theorem w1203_sigma_222_7 : sigma (3 ^ 2 * 5 ^ 2 * 7 ^ 2) = 22971 := by
  rw [w1203_sigma_factor (by norm_num) (by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 3 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 5 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 7 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_sigma_322_11 : sigma (3 ^ 3 * 5 ^ 2 * 11 ^ 2) = 164920 := by
  rw [w1203_sigma_factor (by norm_num) (by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 3 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 5 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 11 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_sigma_332_13 : sigma (3 ^ 3 * 5 ^ 3 * 13 ^ 2) = 1141920 := by
  rw [w1203_sigma_factor (by norm_num) (by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 3 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 5 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 13 by norm_num)]
  norm_num [Finset.sum_range_succ]
theorem w1203_sigma_422_13 : sigma (3 ^ 4 * 5 ^ 2 * 13 ^ 2) = 686433 := by
  rw [w1203_sigma_factor (by norm_num) (by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 3 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 5 by norm_num),
    sigma_prime_pow_sum (show Nat.Prime 13 by norm_num)]
  norm_num [Finset.sum_range_succ]

theorem w1203_f5_le (b : ℕ) : (sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b) ≤ 5 / 4 := by
  have h := sigma_prime_pow_div_le 5 b (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h
theorem w1203_f11_le (c : ℕ) : (sigma (11 ^ c) : ℚ) / (((11 : ℕ) : ℚ) ^ c) ≤ 11 / 10 := by
  have h := sigma_prime_pow_div_le 11 c (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h
theorem w1203_f13_le (c : ℕ) : (sigma (13 ^ c) : ℚ) / (((13 : ℕ) : ℚ) ^ c) ≤ 13 / 12 := by
  have h := sigma_prime_pow_div_le 13 c (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem w1203_f_nonneg {p k : ℕ} : (0 : ℚ) ≤ (sigma (p ^ k) : ℚ) / ((p : ℚ) ^ k) := by
  positivity

/-- **Minimal abundant tuples.** Every abundant `3^a·5^b·r^c` (`a,b,c≥2`,
`r∈{7,11,13}`) dominates one of the four listed minimal abundant tuples μ,
with `I(μ)>2` and excess `E(μ)≥24` (in fact ≥921). -/
theorem w1203_mu_dominates {a b c r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hab : (2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℤ)) < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℤ)) :
    ∃ a0 b0 c0 : ℕ, a0 ≤ a ∧ b0 ≤ b ∧ c0 ≤ c
      ∧ (2 : ℚ) < I (3 ^ a0 * 5 ^ b0 * r ^ c0)
      ∧ 24 + 2 * (3 ^ a0 * 5 ^ b0 * r ^ c0) ≤ sigma (3 ^ a0 * 5 ^ b0 * r ^ c0)
      ∧ ((a0 = 2 ∧ b0 = 2 ∧ c0 = 2 ∧ r = 7)
        ∨ (a0 = 3 ∧ b0 = 2 ∧ c0 = 2 ∧ r = 11)
        ∨ (a0 = 3 ∧ b0 = 3 ∧ c0 = 2 ∧ r = 13)
        ∨ (a0 = 4 ∧ b0 = 2 ∧ c0 = 2 ∧ r = 13)) := by
  have hNpos : 0 < 3 ^ a * 5 ^ b * r ^ c := by
    have hr0 : 0 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
    positivity
  have hI2 : (2 : ℚ) < I (3 ^ a * 5 ^ b * r ^ c) := by
    have h := w7_I_gt_two hNpos hab
    unfold I
    exact h
  rcases hr with rfl | rfl | rfl
  · refine ⟨2, 2, 2, ha, hb, hc, ?_, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · rw [w1203_I_factor (by norm_num) (by norm_num),
        w1203_f3_2, w1203_f5_2, w1203_f7_2]
      norm_num
    · rw [w1203_sigma_222_7]
      norm_num
  · have ha3 : 3 ≤ a := by
      by_contra hlt
      push_neg at hlt
      have ha2 : a = 2 := by omega
      subst ha2
      rw [w1203_I_factor (by norm_num) (by norm_num), w1203_f3_2] at hI2
      have hprod : (13 / 9 : ℚ) * ((sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b))
          * ((sigma (11 ^ c) : ℚ) / (((11 : ℕ) : ℚ) ^ c)) ≤ 143 / 72 := by
        have h1 := w1203_f5_le b
        have h2 := w1203_f11_le c
        have nn2 : (0 : ℚ) ≤ (sigma (11 ^ c) : ℚ) / (((11 : ℕ) : ℚ) ^ c) := w1203_f_nonneg
        calc (13 / 9 : ℚ) * ((sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b))
              * ((sigma (11 ^ c) : ℚ) / (((11 : ℕ) : ℚ) ^ c))
            ≤ (13 / 9) * (5 / 4) * (11 / 10) := by
              apply mul_le_mul _ h2 nn2 (by norm_num)
              exact mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 143 / 72 := by norm_num
      linarith
    refine ⟨3, 2, 2, ha3, hb, hc, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rw [w1203_I_factor (by norm_num) (by norm_num),
        w1203_f3_3, w1203_f5_2, w1203_f11_2]
      norm_num
    · rw [w1203_sigma_322_11]
      norm_num
  · have ha2ne : a ≠ 2 := by
      intro ha2
      subst ha2
      rw [w1203_I_factor (by norm_num) (by norm_num), w1203_f3_2] at hI2
      have hprod : (13 / 9 : ℚ) * ((sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b))
          * ((sigma (13 ^ c) : ℚ) / (((13 : ℕ) : ℚ) ^ c)) ≤ 845 / 432 := by
        have h1 := w1203_f5_le b
        have h2 := w1203_f13_le c
        have nn2 : (0 : ℚ) ≤ (sigma (13 ^ c) : ℚ) / (((13 : ℕ) : ℚ) ^ c) := w1203_f_nonneg
        calc (13 / 9 : ℚ) * ((sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b))
              * ((sigma (13 ^ c) : ℚ) / (((13 : ℕ) : ℚ) ^ c))
            ≤ (13 / 9) * (5 / 4) * (13 / 12) := by
              apply mul_le_mul _ h2 nn2 (by norm_num)
              exact mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 845 / 432 := by norm_num
      linarith
    by_cases ha3 : a = 3
    · have hb3 : 3 ≤ b := by
        by_contra hlt
        push_neg at hlt
        have hb2 : b = 2 := by omega
        subst ha3
        subst hb2
        rw [w1203_I_factor (by norm_num) (by norm_num)] at hI2
        rw [w1203_f3_3, w1203_f5_2] at hI2
        have h2 := w1203_f13_le c
        have nn1 : (0 : ℚ) ≤ (40 / 27 : ℚ) * (31 / 25) := by norm_num
        have hprod : (40 / 27 : ℚ) * (31 / 25)
            * ((sigma (13 ^ c) : ℚ) / (((13 : ℕ) : ℚ) ^ c)) ≤ 16120 / 8100 := by
          calc (40 / 27 : ℚ) * (31 / 25)
                * ((sigma (13 ^ c) : ℚ) / (((13 : ℕ) : ℚ) ^ c))
              ≤ (40 / 27) * (31 / 25) * (13 / 12) :=
                mul_le_mul_of_nonneg_left h2 nn1
            _ = 16120 / 8100 := by norm_num
        linarith
      refine ⟨3, 3, 2, by omega, hb3, hc, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · rw [w1203_I_factor (by norm_num) (by norm_num),
          w1203_f3_3, w1203_f13_2]
        have hf53 : (sigma (5 ^ 3) : ℚ) / ((5 : ℚ) ^ 3) = 156 / 125 := by
          rw [sigma_prime_pow_sum (show Nat.Prime 5 by norm_num)]
          norm_num [Finset.sum_range_succ]
        rw [hf53]
        norm_num
      · rw [w1203_sigma_332_13]
        norm_num
    · have ha4 : 4 ≤ a := by omega
      refine ⟨4, 2, 2, ha4, hb, hc, ?_, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩
      · rw [w1203_I_factor (by norm_num) (by norm_num),
          w1203_f5_2, w1203_f13_2]
        have hf34 : (sigma (3 ^ 4) : ℚ) / ((3 : ℚ) ^ 4) = 121 / 81 := by
          rw [sigma_prime_pow_sum (show Nat.Prime 3 by norm_num)]
          norm_num [Finset.sum_range_succ]
        rw [hf34]
        norm_num
      · rw [w1203_sigma_422_13]
        norm_num

/-- **Excess (second conjunct of `w8FamCond`, full).** -/
theorem w1203_excess_ge {a b c r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hab : (2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℤ)) < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℤ)) :
    24 + 2 * (3 ^ a * 5 ^ b * r ^ c) ≤ sigma (3 ^ a * 5 ^ b * r ^ c) := by
  obtain ⟨a0, b0, c0, ha0, hb0, hc0, hIμ, hEμ, _⟩ :=
    w1203_mu_dominates ha hb hc hr hab
  have hrp : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
  have h5r : 5 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
  set N : ℕ := 3 ^ a * 5 ^ b * r ^ c with hNdef
  set N0 : ℕ := 3 ^ a0 * 5 ^ b0 * r ^ c0 with hN0def
  have hN0pos : (0 : ℚ) < (N0 : ℚ) := by
    rw [hN0def]
    positivity
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    rw [hNdef]
    positivity
  have hleN : (N0 : ℚ) ≤ (N : ℚ) := by
    have h3 : (3 : ℚ) ^ a0 ≤ (3 : ℚ) ^ a :=
      pow_le_pow_right₀ (by norm_num) ha0
    have h5 : (5 : ℚ) ^ b0 ≤ (5 : ℚ) ^ b :=
      pow_le_pow_right₀ (by norm_num) hb0
    have hr' : (r : ℚ) ^ c0 ≤ (r : ℚ) ^ c :=
      pow_le_pow_right₀ (by exact_mod_cast (le_trans (by norm_num) hrp.two_le)) hc0
    have hmul := mul_le_mul (mul_le_mul h3 h5 (by positivity) (by positivity)) hr'
      (by positivity) (by positivity)
    have e1 : ((N0 : ℕ) : ℚ) = (3 : ℚ) ^ a0 * (5 : ℚ) ^ b0 * (r : ℚ) ^ c0 := by
      simp [hN0def]
    have e2 : ((N : ℕ) : ℚ) = (3 : ℚ) ^ a * (5 : ℚ) ^ b * (r : ℚ) ^ c := by
      simp [hNdef]
    rw [e1, e2]
    exact hmul
  have hIμ' : I N0 ≤ I N := by
    rw [hN0def, hNdef, w1203_I_factor hrp h5r, w1203_I_factor hrp h5r]
    have g1 : (sigma (3 ^ a0) : ℚ) / ((3 : ℚ) ^ a0)
        ≤ (sigma (3 ^ a) : ℚ) / ((3 : ℚ) ^ a) :=
      w1203_f_mono (by norm_num) ha0
    have g2 : (sigma (5 ^ b0) : ℚ) / ((5 : ℚ) ^ b0)
        ≤ (sigma (5 ^ b) : ℚ) / ((5 : ℚ) ^ b) :=
      w1203_f_mono (by norm_num) hb0
    have g3 : (sigma (r ^ c0) : ℚ) / ((r : ℚ) ^ c0)
        ≤ (sigma (r ^ c) : ℚ) / ((r : ℚ) ^ c) :=
      w1203_f_mono hrp hc0
    exact mul_le_mul (mul_le_mul g1 g2 w1203_f_nonneg (by positivity)) g3
      w1203_f_nonneg (by positivity)
  have hσN : (sigma N : ℚ) = (I N) * (N : ℚ) := by
    unfold I
    exact (div_mul_cancel₀ (sigma N : ℚ) (ne_of_gt hNpos)).symm
  have hσN0 : (sigma N0 : ℚ) = (I N0) * (N0 : ℚ) := by
    unfold I
    exact (div_mul_cancel₀ (sigma N0 : ℚ) (ne_of_gt hN0pos)).symm
  have hEμQ : (24 : ℚ) ≤ (sigma N0 : ℚ) - 2 * (N0 : ℚ) := by
    have h : ((24 + 2 * N0 : ℕ) : ℚ) ≤ (sigma N0 : ℚ) := by exact_mod_cast hEμ
    push_cast at h
    linarith
  have hmono : (N0 : ℚ) * (I N0 - 2) ≤ (N : ℚ) * (I N - 2) :=
    mul_le_mul hleN (by linarith : I N0 - 2 ≤ I N - 2) (by linarith : (0 : ℚ) ≤ I N0 - 2)
      (le_of_lt hNpos)
  have hgoal : (24 : ℚ) ≤ (sigma N : ℚ) - 2 * (N : ℚ) := by
    have e1 : (sigma N0 : ℚ) - 2 * (N0 : ℚ) = (N0 : ℚ) * (I N0 - 2) := by
      rw [hσN0]; ring
    have e2 : (sigma N : ℚ) - 2 * (N : ℚ) = (N : ℚ) * (I N - 2) := by
      rw [hσN]; ring
    linarith
  have hnat : ((24 + 2 * N : ℕ) : ℚ) ≤ (sigma N : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hnat

/-- Prime divisors of `3^a·5^b·r^c` (`r∈{7,11,13}`) are `≤ 23`. -/
theorem w1203_pmax {a b c r p : ℕ} (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hp : p.Prime) (hpdvd : p ∣ 3 ^ a * 5 ^ b * r ^ c) : p ≤ 23 := by
  have hple : ∀ {q k : ℕ}, q.Prime → p ∣ q ^ k → p = q := by
    intro q k hq hd
    have hd1 : p ∣ q := hp.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime hq).mp hd1 with h | h
    · exact absurd h hp.ne_one
    · exact h
  rcases (hp.dvd_mul.mp hpdvd) with h | h
  · rcases (hp.dvd_mul.mp h) with h | h
    · have : p = 3 := hple (by norm_num) h
      omega
    · have : p = 5 := hple (by norm_num) h
      omega
  · have hpr : r.Prime := by rcases hr with rfl | rfl | rfl <;> norm_num
    have : p = r := hple hpr h
    rcases hr with rfl | rfl | rfl <;> omega

/-- **Slack≥71 for `47<D≤276`** (Cap276 branch), integrated
`w7_slack71_of_le_276` at `q=277`. -/
theorem w1203_slack71_of_le_276 {a b c r D : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hr : r = 7 ∨ r = 11 ∨ r = 13)
    (hab : (2 * ((3 ^ a * 5 ^ b * r ^ c : ℕ) : ℤ)) < (sigma (3 ^ a * 5 ^ b * r ^ c) : ℤ))
    (hDmem : D ∈ (3 ^ a * 5 ^ b * r ^ c).properDivisors)
    (h47 : 47 < D) (h276 : D ≤ 276) :
    (71 : ℤ) ≤ slack (3 ^ a * 5 ^ b * r ^ c) D := by
  have hodd : Odd (3 ^ a * 5 ^ b * r ^ c) := by
    have hro : Odd r := by rcases hr with rfl | rfl | rfl <;> norm_num
    exact ((by norm_num : Odd (3 : ℕ)).pow.mul (by norm_num : Odd (5 : ℕ)).pow).mul hro.pow
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hN0 : (3 ^ a * 5 ^ b * r ^ c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ hr0)
  have hNpos : 0 < 3 ^ a * 5 ^ b * r ^ c := Nat.pos_of_ne_zero hN0
  have hDdvd : D ∣ 3 ^ a * 5 ^ b * r ^ c := (Nat.mem_properDivisors.mp hDmem).1
  have hI2 : (2 * ((277 : ℕ) : ℚ)) / (((277 : ℕ) : ℚ) + 1) < I (3 ^ a * 5 ^ b * r ^ c) := by
    have h2 : (2 : ℚ) < I (3 ^ a * 5 ^ b * r ^ c) := by
      have h := w7_I_gt_two hNpos hab
      unfold I
      exact h
    have hlt : (2 * ((277 : ℕ) : ℚ)) / (((277 : ℕ) : ℚ) + 1) < 2 := by norm_num
    linarith
  exact w7_slack71_of_le_276 (q := 277) hN0 hodd (fun p hp hdvd => w1203_pmax hr hp hdvd)
    hDdvd h276 h47 (by omega) hI2

/-- **Reduction of the `D>276` branch to a profile inequality.** -/
theorem w1203_slack71_of_I_T {N M D : ℕ} {I0 Tbound : ℚ}
    (hMN : M ∣ N) (hN : N ≠ 0) (hM : 0 < M) (hD : D ∣ M) (hD0 : 0 < D)
    (hI : I0 ≤ I M)
    (hT : (∑ e ∈ M.divisors.filter (fun e => e < M / D), ((e : ℚ))⁻¹) ≤ Tbound)
    (hprof : 2 * (D : ℚ) + 47 ≤ (M : ℚ) * (I0 - Tbound)) :
    (71 : ℤ) ≤ slack N D := by
  have hpair := mul_recip_sum_eq hM hD0 hD
  have hMnn : (0 : ℚ) ≤ (M : ℚ) := by positivity
  have htail : (M : ℚ) * (∑ e ∈ M.divisors.filter (fun e => e < M / D), ((e : ℚ))⁻¹)
      ≤ (M : ℚ) * Tbound := mul_le_mul_of_nonneg_left hT hMnn
  have hσM : (sigma M : ℚ) = (I M) * (M : ℚ) := by
    unfold I
    exact (div_mul_cancel₀ (sigma M : ℚ) (by exact_mod_cast ne_of_gt hM)).symm
  have hPsiM : 2 * (D : ℚ) + 47 ≤ (Psi M (D + 1) : ℚ) := by
    have hIM : (M : ℚ) * I0 ≤ (M : ℚ) * (I M) := mul_le_mul_of_nonneg_left hI hMnn
    have hexp : (M : ℚ) * (I0 - Tbound) = (M : ℚ) * I0 - (M : ℚ) * Tbound := by ring
    have hasymm : (M : ℚ) * (I M) = (I M) * (M : ℚ) := by ring
    linarith [hpair, htail, hprof, hσM, hIM, hexp, hasymm]
  have hmono : Psi M (D + 1) ≤ Psi N (D + 1) := Psi_mono_of_dvd hMN hN
  have hnat : 2 * D + 47 ≤ Psi N (D + 1) := by
    have h1 : ((2 * D + 47 : ℕ) : ℚ) ≤ (Psi M (D + 1) : ℚ) := by
      push_cast
      linarith [hPsiM]
    have h2 : 2 * D + 47 ≤ Psi M (D + 1) := by exact_mod_cast h1
    omega
  unfold slack
  have hz : ((2 * D + 47 : ℕ) : ℤ) ≤ (Psi N (D + 1) : ℤ) := by exact_mod_cast hnat
  push_cast at hz
  linarith

end Erdos470
